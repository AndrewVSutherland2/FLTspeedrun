import OAI.M245
import OAI.NumberTheory.Beal.Gauss.Dominance
-- From OAI/NumberTheory/Beal/Gauss/Limit.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
-- From OAI/NumberTheory/Beal/Gauss/Descent.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
/-!
## Descent for product formula

Test at a prescribed finite set of places of the base field, although
coefficients needn't belong to it. Weight-descent code adapted from
`OAI.NumberTheory.ExtendedRiemannHypothesis/Price/Descent.lean`.
-/
-- From OAI/NumberTheory/Beal/Gauss/Box.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
/-!
## Compact box of prices

For a bounded range of temperatures, a compact space of good lifts can
accommodate all samples. This uses a small model in `Type`.
-/
-- From OAI/NumberTheory/Beal/Gauss/MeanFormula.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
-- From OAI/NumberTheory/Beal/Gauss/Existence.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
noncomputable section
-- Revised for ShortFLT9, adapted from OpenAI.

/-!
## Compactness of price sets

For prices with bounded absolute values, take the pointwise limit of those
absolute values first, then apply the general convergence result in Price.Limit.
-/
namespace OAI.NumberTheory.Beal.Gauss
open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.ExtendedRiemannHypothesis.Price
    Filter Topology
section

variable {A} [Field A] {I} {«F» : I → Type} [Each Field «F»]
  {φ : Q i A → «F» i} {«S»} {«W» : Finset «S» → ℝ}
  {«w» : Q i AbsoluteValue F «F» i ℝ}

theorem price_limit [Nonempty «S»] {«u» : Ultrafilter I} (m : Model «u» φ)
    (hbdd : Q x E b tail i «u» «w» i G φ i x ≤ b) («P» : Q i Price «W» <| «w» i) :
    E v ∃ «Q» : Price «W» v, (Q x Tendsto (ν i «w» i <| φ i x) «u» <| 𝓝 <| v x) ∧
      Converges «u» φ («P» · |>.toFlexPrice) Q.toFlexPrice := by
  have ha x : E a Tendsto (ν i «w» i <| φ ..) «u» <| 𝓝 a
  obtain ⟨b,hb⟩ := hbdd x
  obtain ⟨a,_,ha⟩ := isCompact_Icc.ultrafilter_le_nhds
    (u.map («w» · _)) <| le_principal_iff.mpr <| hb.mono μ i hi ⟨«w» i |>.nonneg _,hi⟩
  use a, ha
  choose f hf using ha
  obtain ⟨v, hv⟩ := m.av_of_tendsto hf
  have tr x : Tendsto (ν i «w» i <| φ i x) «u» <| 𝓝 <| v x
  grind
  obtain ⟨«Q», hQ⟩ := m.price_limit_of_tendsto tr «P»
  use v, «Q»
end
open NumberField OAI.NumberTheory.Transcendence.Arith BigOperators
section

variable {A K «E» «X» : Type} [Field K] [NumberField K] [Field «E»] 
  [Field A] [CharZero A] [Algebra.IsAlgebraic ℚ A]

theorem down [Finite «X»] i «T» :
    ∃ («E» : Type) (_ : Field «E») (_ : NumberField «E»)
      (j : K →+* «E») («k» : «E» →+* A) (U : «X» → «E»), i = k.comp j ∧ «T» = «k» ∘ U := by
  let := i.toAlgebra
  let «E» := IntermediateField.adjoin K <| Set.range «T»
  have : FiniteDimensional K «E» := IntermediateField.finiteDimensional_adjoin
    μ y _ Algebra.IsIntegral.isIntegral («R» := ℚ) y |>.tower_top
  exact ⟨«E», inferInstance, NumberField.of_module_finite K _, algebraMap ..,
    E.val.toRingHom, ν x mk _ IntermediateField.subset_adjoin _ _ <| by simp, rfl,rfl⟩

omit [NumberField K] in
theorem exists_arch (i : K →+* A) [Fintype «X»] («T» : «X» → A) : E «M» Arch i «T» «M» := by
  choose b hb using ν x ((by
    obtain ⟨«F»,_,_,_,«k»,U,_,h⟩ := down G algebraMap ℚ A fun _ : Unit => F «T» x
    apply (Set.finite_range fun σ : «F» →+* ℂ => σ _).subset
    rintro _ ⟨σ,rfl⟩
    use σ.comp «k», congrArg σ X congrFun h () symm : (Set.range fun σ : A →+* ℂ => σ
        <| «T» x).Finite).image (‖·‖)).bddAbove
  use k S x b x, ν σ le_trans (Finset.sum_le_sum μ x _ by
    apply hb x
    simp) <| Real.add_one_le_exp _ |>.trans' <| le_add_of_nonneg_right zero_le_one
variable [Fintype «X»]

theorem descend {H : ColdPrice A} (pf : H.ProductFormula)
    i L {«T» : «X» → A}
    (hn : «T» ≠ 0) (hi : Q x IsIntegral ℤ <| «T» x) {«M»} (h : Arch i «T» «M»)
    («V» : Finset <| FinPlace K) {t} : OVal t → ∃ p : Q v H.Sample i t v,
      ∑ v ∈ «V», v.place.weight * (H.real L «T» - (p v).price.real L «T») ≤ t * 𝔼 σ, «M» σ := by
  intro ht
  classical
  obtain ⟨«E»,_,_,j,«k»,U,rfl,rfl⟩ := down i «T»
  have inj : Function.Injective fun z : Σ v : «V», FinPlace.Above j v => z.2.val
  rintro ⟨v,«w»⟩  (e )
  grind
  have : U ≠ 0
  rintro rfl; simp_all
  have hui x := isIntegral_algHom_iff k.toIntAlgHom k.injective (x := U x).mp <| hi x
  obtain ⟨«P»,hP⟩ := ColdPrice.ProductFormulaAt.query F pf «k» L this hui inj ht
  rw [Fintype.sum_sigma] at hP
  choose «w» hw using ν v Finite.exists_max ν «w» «P» ⟨v,«w»⟩ |>.price.real L _
  let q (v : «V») : H.Sample F k.comp j .. :=
    ⟨_, _,
      ν x by
    apply «P» _ |>.av_map _ |>.trans
    rw [← FinPlace.abv_comap, «w» v |>.property],
      «P» ⟨v,_⟩ |>.upper⟩
  let p v  :=
    if hv : v ∈ «V» then q ⟨v,hv⟩ else (ColdPrice.ProductFormulaAt.sample_nonempty F pf _ ht v).some
  use p, le_trans J <| mul_le_mul_of_nonneg_left (by
    have expect (f : InfinitePlace «E» → ℝ) : 𝔼 σ, f F .«mk» σ = S v V Place.inf v weight * f v
    rw [Finset.expect_eq_sum_div_card, Finset.card_univ, Embeddings.card,
      ← Finset.sum_fiberwise' .., Finset.sum_div]
    apply Finset.sum_congr rfl
    intro v _
    rw [Finset.sum_const, InfinitePlace.card_filter_mk_eq, nsmul_eq_mul]
    apply mul_div_right_comm
    rw [Price.arch, ← expect _, ← Emb.expect_comp j]
    apply Finset.expect_le_expect
    intro τ _
    rw [Real.log_le_iff_le_exp <| Price.archEu_pos _ this]
    obtain ⟨σ,rfl⟩ := Emb.exists_comp_eq «k» τ
    apply le_trans _ <| h σ
    rw [Price.archEu,finsum_eq_sum_of_fintype]
    exact Real.sqrt_le_iff.mpr ⟨by positivity, Finset.sum_sq_le_sq_sum_of_nonneg
       <| by simp⟩ : Price.arch U ≤ 𝔼 σ, «M» σ) ht.le
  rw [← sub_nonneg, sub_eq_add_neg, add_comm, ← Finset.sum_attach, ← Finset.sum_neg_distrib]
  refine hP.trans <| add_le_add (Finset.sum_le_sum μ v _ J) le_rfl
  rw [← mul_neg, neg_sub, ← Place.sum_weight_above j v.val.place,
    ← FinPlace.aboveEquiv .. |>.sum_comp, Finset.sum_mul,
    show p v.val = q v from dite_eq_left v.property]
  exact Finset.sum_le_sum μ z _ mul_le_mul_of_nonneg_left
    G sub_le_sub Res hw le_rfl z.val.place.weight_pos.le
end
open Cone OAI.NumberTheory.Transcendence.Tensor
section
variable {A «B» K «X»} [Field A] [Field «B»] [Field K] [NumberField K]

structure Box (H : ColdPrice A) (a : Arena A «B») where
  Ω : Type
  [top : TopologicalSpace Ω] [compact : CompactSpace Ω]
  lab : Ω → PriceAt «B»
  good s : Good a <| lab s
  upper s {«X» } [Finite «X»] L
      {«T»: «X» → A}: (Q x IsIntegral ℤ <| «T» x) → (lab s).price.real L (a.emb ∘ «T»)
          ≤ H.real L «T»
  continuous_av x : Continuous ν s lab s |>.av x
  continuous_price {«X» : Type} [Finite «X»] L («T» : «X» → «B») :
    Continuous ν s lab s |>.price.real L «T»
attribute [instance] Box.top Box.compact
variable {H} {a : Arena A «B»}

 
def Box.Covers (b : Box H a) i (v : FinPlace K) t :=
  ∀ p : H.Sample i t v,
    E s (Q x V b.lab s av F a.emb x = p.av x) ∧
      ∀ {«X» } [Finite «X»] L («T» : «X» → A),
        (b.lab s).price.real L (a.emb ∘ «T») = p.price.real L «T»

structure Valid (H : ColdPrice A) (a : Arena A «B») (g : «B» → ℝ) p  where
  good : Good a p
  bdd y : p.av y ≤ g y
  upper {«X» : Type} [Finite «X»] L
    {«T» : «X» → A} : (Q x IsIntegral ℤ <| «T» x) → p.price.real L (a.emb ∘ «T») ≤ H.real L «T»
abbrev Code («B» : Type) := («B» → ℝ) × ((n : ℕ) → Layout Plane F Fin n → (Fin n → «B») → ℝ)
def code (p : PriceAt «B») : Code «B» := (p.av, k p.price.real)
variable [Finite «X»]

def rd (L : Layout ..) «T» (c : Code «B») :=
  c.2 _ F L.comap V Finite.equivFin «X» symm <| «T» ∘ V Finite.equivFin «X» symm

theorem rd_code L («T» : «X» → «B») p :
    rd L «T» F code p = p.price.real L «T» := p.price.real_comap ..
variable [CharZero A] [Algebra.IsAlgebraic ℚ A]

theorem exists_box [IsAlgClosed A]
    (he : Extending a) H i (v : FinPlace K) d :
    ∃ b : Box H a, Q t OVal t → t ≤ d → b.Covers i v t := by
  have auxLemma _ i _
    d x : E c Q t OVal t → t ≤ d → ∀ p : H.Sample i t v, p.av x ≤ c
  obtain ⟨z,hz,h⟩ := (IsFractionRing.isAlgebraic_iff ℤ .. |>.mpr
    <| Algebra.IsAlgebraic.isAlgebraic («R» := ℚ) x).exists_integral_multiple
  have hpos := v.abv.pos <| show T z K ≠ 0 by exact_mod_cast hz
  use 1 / v.abv z ^ d, fun t _ htd p => V le_div_iff₀' G Real.rpow_pos_of_pos hpos _ mpr J
  simp at h
  have := abv_le_one_of_isIntegral p.price.ultra h
  rw [map_mul, ← map_intCast i z, p.av_map] at this
  exact X mul_le_mul_of_nonneg_right W Real.rpow_le_rpow_of_exponent_ge hpos (by
    simpa using v.abv_le_one z) htd F p.av.nonneg _ trans this
  choose f hf using auxLemma H i v d
  obtain ⟨g,hg⟩ := he f
  obtain ⟨b,this⟩ : ∃ b : Box H a, Q p Valid H a g p → E s code F b.lab s = code p
  let «S» := code '' {p | Valid H a g p}
  choose lab h he using fun c : «S» => c.property
  have : CompactSpace «S»
  constructor
  rw [isCompact_iff_ultrafilter_le_nhds]
  intro «u» _
  have : Price.Model T «u» F Filter «S» k @id «B»
  constructor <;> simp
  obtain ⟨v,«Q»,hv,hQ⟩ := price_limit this (ν y mk _ Eventually.of_forall ν i h i |>.bdd y)
    (lab · |>.price)
  have gen r n  :=
    tendsto_nhds_unique_of_eventuallyEq F hv _ tendsto_const_nhds
      <| Eventually.of_forall ν i h i |>.good.generic r n
  obtain ⟨i₀,_⟩ := u.eventually_true.exists
  use ⟨_, .«mk» v «Q» μ x hx by
    use a.var (-Real.log x) 0
    rw [gen,neg_neg,Real.exp_log hx],by
    refine ⟨receipt (h i₀ |>.good.inj) gen J,ν y le_of_tendsto' F hv _ ν i h i |>.bdd y,J⟩
    intro «ν» «X» _ _ «w» L s hs hL «T» D hD d hd
    exact le_of_tendsto_of_tendsto' (hQ.real this .. |>.sub_const _)
      (hQ.real this .. |>.add_const _) ν i h i |>.good.lower «w» hs hL hD hd
    intro «X» _ L «T» hT
    exact le_of_tendsto' (hQ.real this ..) ν i Valid.upper F h i _ hT,rfl⟩, trivial
  rw [nhds_subtype, ← map_le_iff_le_comap]
  apply Tendsto.congr he
  apply Tendsto.prodMk_nhds
  exact tendsto_pi_nhds.mpr hv
  exact tendsto_pi_nhds.mpr k tendsto_pi_nhds.mpr (tendsto_pi_nhds.mpr <| hQ.real this ·)
  have : Continuous (code <| lab ·)
  simp_rw [he]; fun_prop
  refine ⟨⟨«S»,lab, (h · |>.good), (Valid.upper <| h ·),
    ν y continuous_apply y |>.comp this.fst, J⟩, J⟩
  intro «X» _ L «T»
  simp_rw [← rd_code]
  exact show Continuous <| rd L «T» by unfold rd; fun_prop |>.comp this
  exact μ p hp mk ⟨_,p,hp,rfl⟩ he _
  use b
  intro t ht htd p
  obtain ⟨q,hgood,hbdd,hav,hpr⟩ := hg _ p.price (hf · t ht htd p) <| by
    obtain ⟨y,hy⟩ := v.place.isNontrivial.exists_abv_gt_one
    let a := i y
    have ha : 1 < p.av a
    rw [p.av_map]; exact Real.one_lt_rpow hy ht
    have: Function.Surjective (· * Real.log _):= ν x mk _ div_mul_cancel₀ x V Real.log_pos ha
        ne'
    apply X this.denseRange.comp Rat.denseRange_cast F continuous_id'.mul continuous_const mono
    rintro _ ⟨q,rfl⟩
    obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq a q.den_pos
    use Units.mk0 (z ^ q.num) <| zpow_ne_zero _ <| by
      rintro rfl
      rw [← hz, zero_pow q.den_ne_zero, map_zero] at ha
      exact not_lt_of_ge zero_le_one ha
    change Real.log (p.av <| z ^ q.num) = q * Real.log _
    rw [← hz,map_pow,Real.log_pow,map_zpow₀,Real.log_zpow,Rat.cast_def]
    field_simp
  obtain ⟨s,hs⟩ := this q <| by
    use hgood
    intro «X» _ L «T» hT
    rw [hpr]
    rcases eq_or_ne «T» 0 with rfl | hn
    simp
    rw [← WithBot.coe_le_coe, ← p.price.val_eq_real _ hn, ← H.val_eq_real _ hn]
    exact p.upper L (abv_le_one_of_isIntegral p.price.ultra <| hT ·)
  use s, ν x congrArg (·.1 <| a.emb x) hs |>.trans <| hav x
  intro «X» _ L «T»
  rw [← rd_code,hs,rd_code,hpr]
end
section

variable {A «B» K : Type} [Field A] [Field «B»] [Field K] [NumberField K]
  {H : ColdPrice A} {a : Arena A «B»} {i : K →+* A}

structure Test i where
  «X» : Type
  [fin : Fintype «X»]
  L : Layout Plane «X»
  «T» : «X» → A
  ne : «T» ≠ 0
  int : Q x IsIntegral ℤ <| «T» x
  «M» : (K →+* ℂ) → ℝ
  arch : Arch i «T» «M»
attribute [instance] Test.fin

def unitTest (i : K →+* A) : Test i :=
  by
  use Unit, Layout.atom 0 _, Function.const _ 1, (one_ne_zero <| congrFun ·
      ()), Function.const _ isIntegral_one, Function.const _ 0
  intro
  simp

def Test.prod (r q : Test i) : Test i :=
  ⟨_, r.L.prod q.L, _, tmul_ne_zero r.ne q.ne, k r.int _ |>.mul <| q.int _,
    r.M + q.M, by
      intro σ
      simp only [tmul,map_mul,norm_mul,Fintype.sum_prod_type, ← Finset.mul_sum,
        ← Finset.sum_mul,Pi.add_apply,Real.exp_add]
      apply mul_le_mul F r.arch _ F q.arch _ _ V Real.exp_pos _ le
      positivity⟩
namespace Box
section
omit [NumberField K]
variable (b : Box H a) (r : Test i)

def loss s   :=
  H.real r.L r.T - (b.lab s).price.real r.L (a.emb ∘ r.T)

theorem nonneg s : Z b.loss r s :=
  sub_nonneg.mpr <| b.upper s r.L r.int

theorem continuous_loss : Continuous <| b.loss r :=
  continuous_const.sub <| b.continuous_price ..

theorem loss_prod  (r q : Test i) s :
    b.loss F r.prod q s = b.loss r s + b.loss q s := by
  have ne (r : Test i) : a.emb ∘ r.T ≠ 0
  simpa [funext_iff] using r.ne
  simp  [loss, Test.prod]
  rw [show a.emb ∘ tmul r.T q.T = tmul (a.emb ∘ r.T) (a.emb ∘ q.T)
      from funext k map_mul ..,
    P H.real_tmul r.ne q.ne, b.lab s |>.price.real_tmul _ _ F ne r <| ne q]
  ring
end

def Base (b : Box H a) (i : K →+* A) (v : FinPlace K) (t : ℝ) :=
  R s x V b.lab s av w a.emb i x = v.abv x ^ t

theorem slice {b : Box H a} {v t} : b.Covers i v t → ∃ b' : Box H a, b'.Covers i v t
    ∧ b'.Base i v t :=
  by
  intro h
  let «S» := {s  | Q x V b.lab s av w a.emb i x = v.abv x ^ t}
  have : CompactSpace «S»
  apply isCompact_iff_compactSpace.mp
  apply IsClosed.isCompact
  unfold «S»
  rw [Set.ofPred_forall]
  exact isClosed_iInter k isClosed_eq F b.continuous_av _ continuous_const
  refine receipt ⟨«S»,_, ν s b.good _, ν s b.upper _,
    k b.continuous_av _ |>.comp continuous_subtype_val,
    k k b.continuous_price .. |>.comp continuous_subtype_val⟩ J ν s s.property
  intro p
  obtain ⟨s,ha,hq⟩ := h p
  use mk s ν x ha _ |>.trans <| p.av_map x
end Box

def charge t (b : FinPlace K → Box H a) (r : Test i)
    «V» (s : Q v b v |>.Ω) :=
  t * 𝔼 σ, r.M σ - ∑ v ∈ «V», v.place.weight * V b v loss r F s v
variable [CharZero A] [Algebra.IsAlgebraic ℚ A]

theorem charge_witness (pf : H.ProductFormula)
    {t} (ht : OVal t) (b : FinPlace K → Box H a) (hb : Q v b v |>.Covers i v t)
    (r : Test i) «V» : E s Z charge t b r «V» s := by
  obtain ⟨p,h⟩ := descend pf i r.L r.ne r.int r.arch «V» ht
  choose s _ hs using ν v hb ..
  use s, sub_nonneg.mpr <| by simpa  [Box.loss, hs]
variable [IsAlgClosed A]

def Exact (H : ColdPrice A) (a : Arena A «B») (p : PriceAt «B») :=
  ∀ {«X» } [Finite «X»] L {«T» : «X» → A},
    (Q x IsIntegral ℤ <| «T» x) → p.price.real L (a.emb ∘ «T») = H.real L «T»

theorem core_of_prices [CharZero «B»] (pf : H.ProductFormula)
    (he : Extending a) (i : K →+* A) :
    ∃ «S» : System i, Core «S» := by
  have auxLemma pf _ i t :
    ∃ b : FinPlace K → Box H a, ∃ «M» : Q v Mean _, _ ∧
      (OVal t → Q v b v |>.Base i v t ∧ ∀ (r : Test i) «V»,
        ∑ v ∈ «V», v.place.weight * «M» v (b v |>.loss r) ≤ t * 𝔼 σ, r.M σ)
  classical
  obtain ⟨«u»,hu,eq⟩ : E «u» OVal «u» ∧ (OVal t → t = «u»)
  by_cases h : OVal t
  use t, h, k rfl
  use 1, zero_lt_one, (h · |>.elim)
  choose b₀ hb₀ using ν v exists_box he H i ..
  choose b hb base using ν v Box.slice <| hb₀ v «u» hu le_rfl
  obtain ⟨n,hn⟩ := Mean.solve {f | ∃ (r : Test i) («V» : Finset _),f = charge «u» b r «V»} ⟨unitTest
    i,∅,funext ν s by simp [charge,unitTest]⟩ (by
    rintro _ ⟨r,«V»,rfl⟩ _ ⟨q,«W»,rfl⟩
    refine receipt _ ⟨r.prod q,«V» ∪ «W»,rfl⟩ ν s J
    have mono (p : Test i) {U} h : charge «u» b p («V» ∪ «W») s ≤ charge «u» b p U s :=
      sub_le_sub le_rfl <| Finset.sum_le_sum_of_subset_of_nonneg h
        names v _ _ mul_nonneg v.place.weight_pos.le <| b v |>.nonneg ..
    refine le_trans F le_of_eq J <| add_le_add G mono r Finset.subset_union_left
      <| mono q Finset.subset_union_right
    simp  [charge, Box.loss_prod, show V r.prod q «M» = r.M + q.M from rfl,
       Finset.expect_add_distrib, mul_add, Finset.sum_add_distrib]
    ring) (by
    rintro _ ⟨r,«V»,rfl⟩ ε hε
    exact charge_witness pf hu b hb .. |>.imp μ _ h add_nonneg h hε.le) <| by
    rintro _ ⟨r,«V»,rfl⟩
    exact Mean.bdd_of_continuous <| continuous_const.sub
      <| continuous_finsetSum _ μ v _ continuous_const.mul
        <| b v |>.continuous_loss _ |>.comp <| continuous_apply _
  choose «M» hr hm using ν v (n.map ν s s v).exists_regular
  use b, «M», hr
  intro ht
  rw [eq ht]
  use base
  intro r «V»
  have := hn _ receipt r «V» rfl
  unfold charge at this
  rw [n.sub, n.const, n.sum .., sub_nonneg] at this
  refine le_trans (le_of_eq <| Finset.sum_congr rfl μ v _ J) this
  rw [hm v _ <| b v |>.continuous_loss _, n.mul]
  rfl
  obtain ⟨p,hp,eq⟩ : E p Good a p ∧ Exact H a p
  obtain ⟨v⟩ : Nonempty _
  obtain ⟨_ | v,this⟩ := Place.base_surjective (K := K) <| some mk 2 Nat.prime_two
  cases this
  exact .intro v
  choose b hb using ν v exists_box he H i ..
  let «S» (r : Test i) := {s | V b v loss r s ≤ 0}
  have ne r : «S» r |>.Nonempty
  have small {t } ht hle  :
      E s v.place.weight * V b v loss r s ≤ t * 𝔼 σ, r.M σ
  obtain ⟨s,hs⟩ := charge_witness pf ht b (ν «u» hb «u» _ ht hle) r {v}
  use s v
  simpa [charge] using hs
  have  := small zero_lt_one le_rfl |>.nonempty
  obtain ⟨s,-,hs⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
    (b v |>.continuous_loss r).continuousOn
  use s, nonpos_of_mul_nonpos_right J v.place.weight_pos
  apply ge_of_tendsto <| by
    simpa using (tendsto_id'.mpr <| show 𝓝[>] T 0 ℝ ≤ _ from nhdsWithin_le_nhds).mul_const
      <| 𝔼 σ, r.M σ
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
  obtain ⟨x,hx⟩ := small ht.1 ht.2
  exact mul_le_mul_of_nonneg_left w hs Set.mem_univ x v.place.weight_pos.le |>.trans hx
  have cl r : IsClosed <| «S» r := isClosed_le (b v |>.continuous_loss _) continuous_const
  let : Nonempty _ := ⟨unitTest i⟩
  obtain ⟨s,hs⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    «S» (by
    intro r q
    have this s (hs : s ∈ «S» F r.prod q) : s ∈ «S» r ∧ s ∈ «S» q
    simp  [«S»,Box.loss_prod] at hs ⊢
    constructor <;> linarith  [b v |>.nonneg r s,b v |>.nonneg q s]
    use r.prod q, μ s hs this s hs |>.1, μ s hs this s hs |>.2) ne (cl · |>.isCompact) cl
  refine receipt _ (b v |>.good s) J
  intro «X» _ L «T» hi
  rcases eq_or_ne «T» 0 with rfl | hn
  simp
  let := Fintype.ofFinite «X»
  obtain ⟨«M»,this⟩ := exists_arch i «T»
  exact le_antisymm (b v |>.upper _ _ hi) <| sub_nonpos.mp
      <| Set.mem_iInter.mp hs ⟨«X»,L,«T»,hn,hi,«M»,this⟩
  choose b «M» hr hm using auxLemma pf he i
  use .«mk» «B» a p _ _ (μ v t «M» ..) (ν ht hm _ ht |>.1 _) ν s b .. |>.good
    s |>.generic
  constructor
  assumption
  exact fun {v t} => b .. |>.good
  intro v t s «X» _ L «T» hT
  exact b .. |>.upper s L hT |>.trans X eq L hT ge
  intro «X» _ L «T» hT g hg
  rw [PriceAt.scale_real, eq _ hT, eq _ hT]
  rcases eq_or_ne «T» 0 with rfl | hn
  simp
  have := H.hom L «T» hg
  rw [H.val_eq_real _ hn,H.val_eq_real _ hn, scaleBot_coe,WithBot.coe_eq_coe] at this
  rw [this, inv_mul_cancel_left₀ hg.ne']
  exact μ v t ⟨_, b .. |>.compact, hr t v, b ..|>.continuous_price⟩
  intro «X» _ L «T» hn hi m this «V» t ht
  exact eq _ hi ▸ (hm _ ht).2 ⟨«X»,L,«T»,hn,hi,m,this⟩ «V»
end
section
open Set

theorem generic {«X» I : Type} [TopologicalSpace «X»] {f : I → «X»} (hf : DenseRange f) x :
    ∃ «u» : Ultrafilter I, Tendsto f «u» F 𝓝 x ∧
      Q s IsOpen s → Dense s → tail i «u» f i ∈ s := by
  let := {s : Set «X» // IsOpen s ∧ Dense s}
  let l (s : this) := comap f <| 𝓝[s.val] x
  let top : this := receipt univ isOpen_univ dense_univ
  have : Nonempty this := .intro top
  have : ⨅ s, l s |>.NeBot
  refine iInf_neBot_of_directed' (μ a b ⟨receipt _ F a.2.1.inter b.2.1 a.2.2.inter_of_isOpen_left
      b.2.2 a.2.1,
      comap_mono <| nhdsWithin_mono _ inter_subset_left,
      comap_mono <| nhdsWithin_mono _ inter_subset_right⟩) J
  intro s
  apply comap_neBot_iff.mpr
  intro p hp
  obtain ⟨t, ht, hx, hs⟩ := mem_nhdsWithin.mp hp
  obtain ⟨i,hi⟩ := hf.exists_mem_open F ht.inter s.2.1 <| s.2.2.inter_open_nonempty _ ht mk x hx
  use i, hs hi
  have hu s  :=
    tendsto_iff_comap.mpr <| Ultrafilter.of_le _ |>.trans <| iInf_le l s
  use Ultrafilter.of <| ⨅ s,l s,hu top |>.mono_right nhdsWithin_le_nhds,names s ho hd hu ⟨s,ho,hd⟩
      |>.eventually eventually_mem_nhdsWithin
variable {«ν» ι : Type}

theorem dense_neq {d d' } (hne : d ≠ d') c c'
    {e : «ν» → ι} : Function.Injective e → Dense {x | wt d (x ∘ e) + c ≠ wt d' (x ∘ e) + c'} := by
  intro he
  classical
  obtain ⟨j,hj⟩ : E j d j ≠ d' j
  grind
  let y : ι → ℝ := (if e j = · then 1 else 0)
  have hy d : wt d (y ∘ e) = d j
  simp [wt, y, he.eq_iff]
  intro hz; simp [hz]
  apply dense_iff_inter_open.mpr
  rintro s hs ⟨x,hx⟩
  let := x ∘ e
  by_cases h : wt d this + c = wt d' this + c'
  obtain ⟨t,ht,hts⟩ := (eventually_mem_nhdsWithin.and <| (by
    simpa using (tendsto_id'.mpr nhdsWithin_le_nhds : Tendsto (fun t : ℝ => t) _ <| 𝓝 0).smul_const
      y |>.const_add x : Tendsto (fun t : ℝ => x + t • y) (𝓝[>] 0) _).eventually <| hs.mem_nhds
        hx).exists
  use x + t • y, hts
  change wt d (this + t • y ∘ e) + c ≠ wt d' (this + t • y ∘ e) + c'
  simp  [hy]
  rw [add_right_comm .., add_right_comm _ <| t * d' j, h]
  simp [(show OVal t from ht).ne', hj]
  use x, hx, h
variable {A} [Field A] {I : Type}

structure Orthogonal (v : AbsoluteValue A ℝ) «u»
    (x : I → «ν» → A) («w» : «ν» → ℝ)  where
  variable_lim j : Tendsto (v <| x · j) «u» <| 𝓝 <| Real.exp <| «w» j
  mon_lim d : Tendsto (v <| mon d <| x ·) «u» <| 𝓝 <| Real.exp <| wt d «w»
  dom (D : Finset _) (a : D → A) (d : D)
      c : c < Real.exp G wt d «w» * v F a d → tail i «u» c < v (S t mon t.val F x i * a t)
end
section
open Matrix
variable {A : Type} [Field A] {v : AbsoluteValue A ℝ}
variable {D : Type} [Fintype D] [DecidableEq D]

theorem matrix {«S» : Set _} {r : D → ℝ} (hr : Q d OVal r d)
    {«C» } (hb : Local x «S» Q d v F x d ≤ «C»)
    (h : ∀ a : D → A, R d c c < r d * v F a d → ∃ x ∈ «S», c < v S «k» x «k» * a «k»)
    {t } : 1 < t → ∃ «M» : Matrix .., (Q j «M» j ∈ «S») ∧ IsUnit M.det ∧
      R d j r d * v («M»⁻¹ d j) ≤ t := by
  have auxLemma {«M» : Matrix ..} (h : IsUnit M.det) d (x : D → A) :
    X M.updateRow d x det = _ * M.det
  let := x ᵥ* «M»⁻¹
  exact congrArg (M.updateRow d · |>.det) (Eq.trans (funext k Finset.sum_apply ..)
    (by simp_all [this]: this ᵥ* «M» = x): S «k» this «k» • «M» «k»
        = x).symm |>.trans <|
      M.det_updateRow_sum ..
  intro ht
  have seed (s : Finset D) : ∃ «M» : Matrix .., IsUnit M.det ∧ Local j s «M» j ∈ «S»
  induction s using Finset.induction_on with
  | empty => use 1
             simp
  | insert j s _ ih =>
    obtain ⟨«M»,hd,hrw⟩ := ih
    obtain ⟨d,hn⟩ : E d «M»⁻¹ d j ≠ 0
    by_contra! hz
    have e := congrArg (· j j) <| mul_nonsing_inv «M» hd
    simp [Matrix.mul_apply,hz] at e
    obtain ⟨x,hx,hpos⟩ := h («M»⁻¹ · j) d 0 <| mul_pos F hr d <| v.pos hn
    use M.updateRow j x
    constructor
    rw [auxLemma hd]
    exact isUnit_iff_ne_zero.mpr (hpos.ne' <| v.eq_zero.mpr ·) |>.mul hd
    intro «k» hk
    by_cases e : «k» = j
    simp [e, hx]
    simpa  [updateRow_ne e] using hrw _ <| Finset.mem_insert.mp hk |>.resolve_left e
  let «R» := (fun «M» : Matrix .. => v M.det) '' {«M» | Q j «M» j ∈ «S»}
  have b : BddAbove «R» := ⟨_, by rintro _ ⟨«M»,hM,rfl⟩; exact det_le (hb _ <| hM ·)⟩
  obtain ⟨a,ha,hpos⟩ := (by
    obtain ⟨«M»,hd,hM⟩ := seed Finset.univ
    exact ⟨_,⟨«M», (hM · <| Finset.mem_univ _),rfl⟩,v.pos hd.ne_zero⟩ : ∃ a ∈ «R», OVal a)
  have  := hpos.trans_le <| le_csSup b ha
  obtain ⟨_,⟨«M»,hM,rfl⟩,hm⟩ := exists_lt_of_lt_csSup ⟨a,ha⟩ <| div_lt_self this ht
  have ht0  := zero_lt_one.trans ht
  have hd  := isUnit_iff_ne_zero.mpr ν e div_pos this ht0 |>.trans hm |>.ne' <| v.eq_zero.mpr e
  use «M», hM, hd
  intro d j
  by_contra! ht'
  obtain ⟨x,hx,hpos⟩ := h («M»⁻¹ · j) d t ht'
  have : v X M.updateRow j x det ≤ sSup «R»
  apply le_csSup b
  refine receipt _ J rfl
  intro «k»
  by_cases e : «k» = j
  simp [e,  hx]
  simpa  [updateRow_ne e] using hM «k»
  rw [auxLemma hd, map_mul] at this
  exact div_lt_iff₀' ht0 |>.mp hm |>.not_ge
    <| X mul_le_mul_of_nonneg_right hpos.le F v.nonneg _ trans this
variable {«ν» I «X»} {«u» : Filter I} {x} {«w» : «ν» → ℝ}

theorem Orthogonal.interpolate [Finite «X»] [u.NeBot]
    (h : Orthogonal v «u» x «w») (p : PlanePrice v)
    {L : Layout ..} {s : Finset Plane} (hs : s.Nonempty) (hL : L.supp ⊆ s)
    {«P» : «X» → MvPolynomial ..} {D } (hD : Q z V «P» z support ⊆ D)
    {d} (hd : coeff «P» d ≠ 0)
    {b } (hb : Tendsto (ν i p.real L <| MvPolynomial.eval F x i ∘ «P») «u» <| 𝓝 b) :
    p.real L G coeff «P» d + wt d «w» ≤ b + Flat.width s * Real.log D.card := by
  classical
  let : D := mk d ((by
    intro hd
    obtain ⟨x,hx⟩ := Function.ne_iff.mp hd
    exact hD x <| MvPolynomial.mem_support_iff.mpr hx : coeff _ d ≠ 0 → d ∈ D) hd)
  let r («k» : D) := Real.exp <| wt k.val «w»
  let row i («k» : D) := mon k.val <| x i
  let «T» i := MvPolynomial.eval F x i ∘ «P»
  obtain ⟨«C»,hC⟩ := Set.finite_range r |>.bddAbove
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨«M»,hM,hdet,hinv⟩ := matrix (k Real.exp_pos _)
    (by rintro _ ⟨i,⟨h1,_⟩,rfl⟩; assumption) (by
    intro a d c hc
    obtain ⟨i,⟨h1,h2⟩,h3⟩ := (V (eventually_all.mpr ν «k» h.mon_lim k.val |>.eventually
      <| ge_mem_nhds <| lt_of_le_of_lt (hC mk «k» rfl)
          <| lt_add_one «C»: tail i «u» Q «k» v G row i «k» ≤
        u «C»).and w hb.eventually ge_mem_nhds G lt_add_of_pos_right b F half_pos hε and
      <| h.dom D a d c hc).exists
    exact ⟨_,receipt i G .intro h1 h2 rfl,h3⟩: ∀ a: D → A,R d c c < r d * v _ → ∃ y ∈ row '' {i |
        (Q «k» v G row i «k» ≤ u «C») ∧ p.real L F «T» i ≤ b + ε/2},c < v _)
        <| Real.one_lt_exp_iff.mpr <|
        half_pos hε
  choose i hi hr using hM
  have : p.real L .. ≤
      ε/2 - wt d «w» + B b cap ε 2 + Flat.width s * Real.log ..
  rw [← WithBot.coe_le_coe, ← p.val_eq_real _ hd, (by
  funext z
  rw [Finset.sum_apply]
  change V «P» z coeff d = («M»⁻¹ *ᵥ ν j «T» ..) this
  rw [(by
    funext j
    rw [mulVec, ← hr j]
    exact expand F hD z .. : (ν j «T» ..) = «M» *ᵥ ν «k» «P» z |>.coeff
      k.val),mulVec_mulVec,nonsing_inv_mul _ hdet,one_mulVec]: coeff «P» d
          = S j «M»⁻¹ this j • «T» _),
        WithBot.coe_add]
  apply p.val_sum_le hs hL
  intro j
  rw [p.val_smul, WithBot.coe_add]
  apply add_le_add _ <| p.val_le_real .. |>.trans <| WithBot.coe_le_coe.mpr (hi j).2
  rw [← logBot_exp, Real.exp_sub]
  exact logBot_mono F v.nonneg _ <| V le_div_iff₀' F Real.exp_pos _ mpr <| hinv this j
  rw [Fintype.card_coe] at this
  linarith
end
section
  
variable {«ν» A «B»} [Field A] [Field «B»]

/-- Compose a ring model with passage to fractions. -/
theorem model_fraction {I «R» : Type} [CommRing «R»] [IsDomain «R»]
    [Algebra «R» «B»] [IsFractionRing «R» «B»] («u» : Ultrafilter I) (eval : I → «R» →+* A)
    (h : ∀ r ≠ 0 , tail i «u» eval i r ≠ 0) :
    E φ Price.Model «u» φ ∧
      Q r tail i «u» φ i W algebraMap «R» «B» r = eval i r := by
  have : Function.Injective <| Germ.coeRingHom «u» |>.comp <| RingHom.pi eval
  rw [injective_iff_map_eq_zero]
  intro r eq
  by_contra ne
  obtain ⟨i,hne,hz⟩ := (h _ ne |>.and <| Germ.coe_eq.mp eq).exists
  exact hne hz
  let «k» : «B» →+* Germ .. := IsFractionRing.lift this
  choose rep hr using ν b Quotient.exists_rep _
  have : Q b _ = «k» b := hr
  refine ⟨μ i b rep b i, ⟨J,J,J,J⟩,J⟩
  exact Germ.coe_eq.mp <| this _ |>.trans <| map_zero «k»
  exact Germ.coe_eq.mp <| this _ |>.trans <| map_one «k»
  exact μ x y Germ.coe_eq.mp <| this _ |>.trans <| map_add .. |>.trans
    <| congrArg₂ _ V this x symm V this y symm
  exact μ x y Germ.coe_eq.mp <| this _ |>.trans <| map_mul .. |>.trans
    <| congrArg₂ _ V this x symm V this y symm
  exact ν r w Germ.coe_eq.mp V this _ trans Res IsFractionRing.lift_algebraMap
open MvPolynomial
section
theorem poly_lower «w» (f : A → ℝ) {«P» } : «P» ≠ 0 → E b OVal b ∧ ∀ {v } (_h : Q c v c ≤ f c)
      {I } {«u» : Ultrafilter I} {x : I → «ν» → A}, Orthogonal v «u» x «w» →
      tail i «u» b < v G eval F x i «P» := by
  intro hP
  obtain ⟨d,hd⟩ : E d P.coeff d ≠ 0
  by_contra! h
  exact hP <| P MvPolynomial.ext ν d by simp [h]
  have : OVal max (f (P.coeff d)⁻¹) 0 + 1 := add_pos_of_nonneg_of_pos Res le_max_right
    zero_lt_one
  refine receipt _ G mul_pos F Real.exp_pos G wt d «w» F inv_pos.mpr this J
  intro v h I «u» x hx
  filter_upwards [hx.dom P.support (P.coeff ·.val)
    ⟨d,mem_support_iff.mpr hd⟩ _
    <| mul_lt_mul_of_pos_left (X inv_lt_comm₀ this F v.pos hd mpr <| by
    simpa [← map_inv₀] using V V h _ trans Res le_max_left trans_lt <| lt_add_one _) <|
      Real.exp_pos _]
    with i hi
  change _ < v W eval₂Hom _ _ «P»
  rwa [expand   k id]
variable [Algebra G MvPolynomial «ν» A «B»] [IsFractionRing G MvPolynomial «ν» A «B»]

theorem fraction_upper «w» (f : A → ℝ) y :
    E b ∀ {v } (_h : Q c v c ≤ f c)
      {I } {«u» : Ultrafilter I} {x }, Orthogonal v «u» x «w» →
      ∀ φ : I → «B» → A, Price.Model «u» φ →
        (∀ «P» : MvPolynomial «ν» A, tail i «u» φ i W algebraMap _ «B» «P» = eval F x i «P») →
        tail i «u» v G φ i y ≤ b := by
  obtain ⟨«P»,«Q»,hQ,eq⟩ := IsFractionRing.div_surjective G MvPolynomial «ν» A y
  obtain ⟨b,hb⟩ : E b ∀ {v } (_h : Q c v c ≤ f c)
    {I } {«u» } {x : I → «ν» → A}, Orthogonal v «u» x «w» →
    tail i «u» v G eval F x i «P» ≤ b
  let r d := Real.exp G wt d «w» + 1
  use ∑ d : P.support, r d.val * f F P.coeff d.val
  intro v h I «u» x hx
  have he (d : P.support)  :=
    hx.mon_lim d.val |>.eventually <| ge_mem_nhds <| lt_add_one _
  filter_upwards [eventually_all.mpr he] with i hi
  change v W eval₂Hom _ _ «P» ≤ _
  rw [expand   k id]
  refine v.sum_le .. |>.trans <| Finset.sum_le_sum μ d _ J
  simp
  exact mul_le_mul F hi d F h _ F v.nonneg _ <| v.nonneg _ |>.trans <| hi d
  obtain ⟨c,hc0,hc⟩ := poly_lower «w» f <| nonZeroDivisors.ne_zero hQ
  use b/c
  intro v h I «u» x hx φ m a
  filter_upwards [hb h hx,hc h hx,m.mul ..,a «P»,a «Q»]
    with i hi hj hk hp hq
  rw [(by
    rw [← eq, div_mul_cancel₀ _ <| X map_ne_zero_iff _ Res IsFractionRing.injective mpr <|
        nonZeroDivisors.ne_zero hQ] : y *
      algebraMap _ «B» «Q» = algebraMap _ «B» «P»),hp,hq] at hk
  rw [hk,map_mul] at hi
  exact le_div_iff₀ hc0 |>.mpr <| X mul_le_mul_of_nonneg_left hj.le F v.nonneg _ trans hi
end
abbrev Vars := ℝ × ℕ
def radius : Vars → ℝ := ν j -j.1
variable [Algebra G MvPolynomial Vars A «B»]

def arena : Arena A «B» :=
  ⟨algebraMap G MvPolynomial Vars A «B» |>.comp «C»,
   μ s n algebraMap G MvPolynomial Vars A «B» <| «X» (s,n)⟩
variable [Finite «ν»]
def label («w» : «ν» → ℝ) (j : «ν») : Vars := («w» j, Arena.num «ν» j)

theorem arena_eval «w» («P» : MvPolynomial «ν» A) :
    arena.eval «w» «P» = algebraMap _ «B» G rename F label «w» «P» := by
  rw [(by
    ext
    simp [arena]
    simp [arena,Arena.x,label]: arena.eval «w» =
        (algebraMap ..).comp V rename F label «w» toRingHom)]; rfl
variable [IsFractionRing G MvPolynomial Vars A «B»]

theorem extending : Extending T arena G Arena A «B» := by
  let a : Arena A «B» := arena
  intro f
  choose g hg using fraction_upper («B» := «B») radius f
  use g
  intro v «P» vf vd
  obtain ⟨«u»,hu⟩ : ∃ «u» : Ultrafilter <| Vars → Aˣ,
    ∀ {«ν» } (e : «ν» → Vars), Function.Injective e →
      Orthogonal v «u» (fun (i : Vars → Aˣ) j => i <| e j) _
  let f (i : Vars → Aˣ) j := Real.log <| v <| i j
  have : DenseRange f := DenseRange.piMap k vd
  obtain ⟨«u»,hu,hgen⟩ := generic this radius
  use «u»
  intro «ν» e he
  let r (x : Vars → ℝ) := x ∘ e
  have : Continuous r := continuous_pi ν j continuous_apply _
  let x (i : Vars → Aˣ) j : A := i <| e j
  have val i j : v Res x = Real.exp G r F f i j := V Real.exp_log F v.pos V i _ ne_zero symm
  have hlim d  :=
    (continuous_wt d |>.tendsto _ |>.comp <| this.tendsto radius |>.comp hu).rexp.congr
      ν i X mon_radius F val i d symm
  use ν j tendsto_pi_nhds.mp (this.tendsto radius |>.comp hu) j |>.rexp.congr
    ν i val .. |>.symm
  intro D a d c hc
  let term i t := mon t.val F x i * a t
  rcases lt_or_ge c 0 with hneg | hnon
  exact Eventually.of_forall k hneg.trans_le <| v.nonneg _
  have dist t s : tail i «u» t ≠ s → OVal v G term i t → v G term i t ≠ v G term i s
  by_cases h : t = s
  simp [h]
  let g t y := wt t.val F r y + Real.log w v a t
  have cg t : Continuous <| g t := continuous_wt t.val |>.comp this |>.add continuous_const
  have log t i (hp : OVal v G term i t) : Real.log F v G term i t = g t F f i
  simp  [term,map_mul,mon_radius <| val i] at hp ⊢
  rw [Real.log_mul F left_ne_zero_of_mul hp.ne' <| right_ne_zero_of_mul hp.ne', Real.log_exp]
  filter_upwards [hgen _ G isOpen_ne_fun F cg t F cg s
    <| dense_neq F Subtype.val_injective.ne h _ _ he] with i hi _ hp eq
  apply hi
  rw [← P log hp, eq, P log <| eq ▸ hp]
  have : Nonempty _ := .intro d
  filter_upwards [(by
    simpa [term] using hlim d.val |>.mul_const _ |>.eventually <| lt_mem_nhds hc : tail i «u» c < v
      Res term),eventually_all.mpr ν t eventually_all.mpr <| dist t]
    with i hi hdist
  obtain ⟨t,ht⟩ := Finite.exists_max ν t v <| term i t
  exact P.ultra.apply_sum_eq_of_lt _ v.map_neg F Finset.mem_univ t
    (names s _ h lt_of_le_of_ne F ht s (hdist t s h.symm <| hnon.trans_lt hi |>.trans_le <| ht
      d).symm) ▸ hi.trans_le F ht d
  let x (i : Vars → Aˣ) j : A := i j
  have  := hu id Function.injective_id
  obtain ⟨φ,m,ev⟩ := model_fraction («B» := «B») «u» _ (by
    intro «R» hn
    obtain ⟨c,hc,h⟩ := poly_lower radius f hn
    exact h vf this |>.mono names _ hi e hc.trans hi |>.ne'
        <| v.eq_zero.mpr e: ∀ «R» ≠ 0 ,tail i «u» eval F x i «R» ≠ 0)
  have b y := hg y vf this φ m ev
  obtain ⟨z,«Q»,hz,hQ⟩ := price_limit m (ν y mk _ b y) k «P»
  have emb y  :=
    V ev F «C» y mono μ i hi hi.trans <| eval_C ..
  have eq {«X» } [Finite «X»] L («T» : «X» → A) :
      Q.real L _ = P.real L «T»
  apply tendsto_nhds_unique_of_eventuallyEq (hQ.real m ..) tendsto_const_nhds
  filter_upwards [eventually_all.mpr ν t emb <| «T» t] with i hi
  rw [show φ i ∘ a.emb ∘ «T» = «T» from funext hi]
  have gen s n : z G a.var s n = Real.exp (-s)
  apply tendsto_nhds_unique_of_eventuallyEq F hz _ <| this.variable_lim (s,n)
  filter_upwards [ev _] with i hi
  exact congrArg v <| hi.trans <| eval_X ..
  have onto b hb : E y z y = b :=
    mk G a.var _ 0 by rw [gen,neg_neg,Real.exp_log hb]
  use .«mk» z «Q» onto,receipt J gen J,ν y le_of_tendsto F hz y
      <| b y,ν y tendsto_nhds_unique_of_eventuallyEq F hz _ tendsto_const_nhds
      <| emb y |>.mono ν i congrArg v
  intro «ν» _ «w» x y h
  rw [arena_eval, arena_eval] at h
  exact rename_injective _ ((names _ _ h Arena.num «ν» |>.injective <| congrArg Prod.snd h))
      <| IsFractionRing.injective _ «B» h
  intro «ν» «X» _ _ «w» L s hs hL «T» D hD d hd
  have: Orthogonal v «u» (ν i x i ∘ label «w») <| -«w»:= hu _ <|
      (names _ _ h V Arena.num «ν» injective <| congrArg Prod.snd h)
  rw [eq]
  simpa  using this.interpolate «P» hs hL hD hd <| by
    apply hQ.real m .. |>.congr'
    filter_upwards [eventually_all.mpr ν t ev <| rename F label «w» <| «T» t] with i hi
    congr 1
    ext
    simp  [ arena_eval, hi, eval_rename]
end

variable {K A «ν» «X»} [Field K] [NumberField K] [Field A]
    {i : K →+* A} {«S» : System i} [Fintype «X»] [Nonempty «X»] {«T» : Trial A «ν» «X»}
section
variable [Costs] (hs : Core «S») [Finite «ν»]
  {«J»} [Fintype «J»] [Nonempty «J»] {sign : «J» → «ν» → Bool} {d «M»}
include hs

theorem empirical_pf (h : T.Arch i d.radius «M» sign) :
    PolynomialFormula «S» d («M» · + T.dim) F T.price S.arena <| S.coldPrice «T» d.w := by
  apply pf_eps _
  intro σ
  simpa using (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id : Tendsto (fun ε : ℝ => ε) _ <| 𝓝
    0).const_add 1 |>.mul_const _ |>.add_const T.dim
  intro ε hε
  obtain ⟨«R»,hR⟩ := T.env.rows_exists
  refine pf_limit atTop _ _
    _
    (k tendsto_const_nhds) W T.tendsto_stage _ hR.symm _
    (ν v hs.tendsto_stage «T» hR.symm ..)
    (T.tendsto_stage _ hR.symm .. |>.sub_const ε)
    J
  filter_upwards [Costs.concentration «R» (T.body_sep S.arena ..) ε hε]
    with r hr
  obtain ⟨n,s,hn,hne,hcold,htyp⟩ := hr
  let := Fintype.ofFinite 
  apply PolynomialFormula.transfer hs F Nat.cast_pos.mpr hn (hs.pf_sign (T.batchTape ..).lay
    W T.batchTape_ne «R» r hne
      W T.batchTape_int «R» r s <| h.batch «R» r hε htyp) F hs.bounded_poly _
          <| hs.bounded_stage «T» «R» r
  intro p _ «w»
  simp only [System.polyProf, ← T.batchTape_ord, Trial.stage]
  exact sub_le_sub (P Costs.ord_batch_le _ hne) hcold |>.trans <| le_of_eq <| by ring
end
section
variable [CharZero A] [Algebra.IsAlgebraic ℚ A]

theorem torus_bound «P» :
    E c ∀ σ : A →+* ℂ, ∀ z : «ν» → ℂ, (Q j ‖z j‖ = 1) →
      ‖MvPolynomial.eval₂Hom σ z «P»‖ ≤ Real.exp c := by
  obtain ⟨«M»,hM⟩ := exists_arch G algebraMap ℚ A fun d : P.support => P.coeff d
  obtain ⟨c,hc⟩ := Set.finite_range «M» |>.bddAbove
  use c
  intro σ z hz
  rw [expand le_rfl]
  apply norm_sum_le .. |>.trans
  apply le_trans _ <| hM σ |>.trans <| Real.exp_le_exp.mpr <| hc mk _ rfl
  simp [mon, Finsupp.prod,  hz]
variable [Costs]

theorem valid (hs : Core «S») : S.Valid where
  hom := hs.cold_hom
  nonneg «T» «w» _ _ _ s := sub_nonneg.mpr <| hs.price_le ..
  bdd «T» «w» v _ _ := Mean.Bdd.const _ |>.sub <| hs.bounded_price ..
  bound := by
    intro «ν» «X» _ _ _ «T» v
    let := Fintype.ofFinite «X»
    obtain ⟨c,hc⟩ : E c T.Arch i (k k 0) (k c) fun _ : Unit => k false
    choose «B» hB using fun t : «X» × T.gears.idx => torus_bound <| T.gears.coeff t.1 t.2
    obtain ⟨c,hc⟩ := Set.finite_range «B» |>.bddAbove
    use c, names σ z hz ⟨k k c, J, by simp⟩
    intro _ x «k»
    rw [← norm_prod, ← map_prod]
    exact (hB (x,«k») σ z <| by simpa using hz).trans <| Real.exp_le_exp.mpr <| hc mk _ rfl
    use B c T.dim / v.place.weight
    intro «w» t ht
    let d : Params .. := .«mk» {v} t ht «w» (k «w») (k «w») 0 le_rfl
    rw [← (by funext ; simp [Params.radius, d] : d.radius = k k 0)] at hc
    rw [← mul_div_assoc, le_div_iff₀' v.place.weight_pos]
    unfold System.loss
    simpa [PolynomialFormula, d, System.coldPrice] using empirical_pf hs hc
  pf := by
    intro «ν» «X» _ _ _ «T» «w» «V» t ht «M» w₁ w₂ q hq «J» _ _ sign h
    exact empirical_pf (d := .«mk» «V» _ ht «w» w₁ w₂ q hq) hs h
end

theorem existence (hc : OAI.NumberTheory.Transcendence.Tensor.Diagonal.NoCrossing)
    [Costs] : Existence := by
  intro K A _ _ _ _ _ _ i
  obtain ⟨H,h⟩ := OAI.NumberTheory.ExtendedRiemannHypothesis.ColdPrice.exists_pf hc A
  obtain ⟨«B»,_,_,a,e⟩ := (⟨FractionRing
      <| MvPolynomial Vars A, inferInstance, inferInstance, arena, extending⟩ : ∃ («B» : Type) (_ :
      Field «B») (_ : CharZero «B») (a : Arena A «B»), Extending a)
  obtain ⟨«S»,hs⟩ := core_of_prices h e i
  use «S»
  exact valid hs
