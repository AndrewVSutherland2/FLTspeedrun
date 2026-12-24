import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Envelope.Close
import OAI.M93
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

open Topology
section

variable {A} [Field A] {I} {«F» : I → Type} [Field.Each «F»]
  {φ : Q i A → «F» i} {«S»} {«W» : Finset «S» → ℝ}
  {«w» : Q i AbsoluteValue F «F» i ℝ}

theorem _root_.Filter.Model.gaussPrice_limit [Nonempty
    «S»] {«u» : Ultrafilter I} (m : Filter.Model «u» φ)
    (hbdd : Q x E b tail i «u» «w» i G φ i x ≤ b) («P» : Q i «W».Price F «w» i) :
    E v ∃ «Q» : «W».Price v, (Q x Filter.Tendsto (ν i «w» i <| φ i x) «u» w 𝓝 v x) ∧
      Q.toFlexPrice.Converges «u» φ J V «P» toFlexPrice := by
  have ha x : E a Filter.Tendsto (ν i «w» i Res φ) «u» F 𝓝 a
  let mk b hb := hbdd x
  let receipt a _ ha := CompactIccSpace.isCompact_Icc.ultrafilter_le_nhds F u.map J F «w» _ w
      Filter.le_principal_iff.mpr
      hb.mono μ i hi ⟨«w» i |>.nonneg _,hi⟩
  use a, ha
  choose f hf using ha
  let mk v hv := m.av_of_tendsto hf
  let mk «Q» hQ := m.price_limit_of_tendsto (v := v) (by grind) «P»
  grind
end
open BigOperators
section

variable {A «K» «E» «X» : Type} [Field «K»] [NumberField «K»] [Field «E»]
  [Field A] [CharZero A] [Algebra.IsAlgebraic ℚ A]

theorem _root_.RingHom.gaussDown [Finite «X»] i «T» :
    ∃ («E» : Type) (_ : Field «E») (_ : NumberField «E»)
      (j : «K» →+* «E») («k» : «E» →+* A) (U : «X» → «E»), i = k.comp j ∧ «T» = «k» ∘ U := by
  let := i.toAlgebra
  let «E» := IntermediateField.adjoin «K» <| Set.range «T»
  have : FiniteDimensional «K» «E» := IntermediateField.finiteDimensional_adjoin
    Local y Algebra.IsIntegral.isIntegral («R» := ℚ) y |>.tower_top
  exact ⟨«E», inferInstance, NumberField.of_module_finite «K» _, Algebra.algebraMap ..,
    E.val.toRingHom, ν x mk _ P IntermediateField.subset_adjoin Res Set.mem_range_self, rfl,rfl⟩

def _root_.RingHom.exists_arch (i : «K» →+* A) [Fintype «X»] («T» : «X» → A) : E «M» i.gaussArch
    «T» «M» := by
  choose b hb using ν x (by
    let receipt «F» _ receipt _ _ mk «k» receipt U _ h := RingHom.gaussDown G Algebra.algebraMap ℚ
        A fun _
        : Unit => F «T» x
    apply (Set.finite_range fun σ : «F» →+* ℂ => σ _).subset
    rintro _ ⟨σ,rfl⟩
    use σ.comp «k», congrArg σ V h.congrFun () symm : (Set.range fun σ : A →+* ℂ => σ
        <| «T» x).Finite) |>.image (‖·‖) |>.bddAbove
  use k S x b x, ν σ le_trans (Finset.sum_le_sum Local x by
    apply hb x
    simp) F V Real.add_one_le_exp _ trans' zero_le_one.le_add_of_nonneg_right
variable [Fintype «X»]

end

section
variable {A «B» «K» «X»} [Field A] [Field «B»] [Field «K»] [NumberField «K»]

structure _root_.ExtendedRiemannHypothesis.ColdPrice.Box (H : ExtendedRiemannHypothesis.ColdPrice
    A) (a : Gauss.Arena A «B») where
  Ω : Type
  [top : TopologicalSpace Ω] [compact : CompactSpace Ω]
  lab : Ω → Cone.PriceAt «B»
  good s : a.Good F lab s
  upper s {«X» } [Finite «X»] L
      {«T»: «X» → A}: (Q x IsIntegral ℤ <| «T» x) → (lab s).price.real L (a.emb ∘ «T»)
          ≤ H.real L «T»
  continuous_av x : Continuous ν s lab s |>.av x
  continuous_price {«X» : Type} [Finite «X»] L («T» : «X» → «B») :
    Continuous ν s lab s |>.price.real L «T»
attribute [instance] ExtendedRiemannHypothesis.ColdPrice.Box.top
    ExtendedRiemannHypothesis.ColdPrice.Box.compact
variable {H} {a : Gauss.Arena A «B»}

def _root_.ExtendedRiemannHypothesis.ColdPrice.Box.Covers (b :
    ExtendedRiemannHypothesis.ColdPrice.Box H a) i (v : FinPlace «K») t :=
  ∀ «p» : H.Sample i t v,
    E s (Q x V b.lab s av F a.emb x = p.av x) ∧
      ∀ {«X» } [Finite «X»] L («T» : «X» → A),
        V b.lab s price.real L J W a.emb «T» = p.price.real L «T»

structure _root_.ExtendedRiemannHypothesis.ColdPrice.Valid (H : ExtendedRiemannHypothesis.ColdPrice
    A) (a : Gauss.Arena A «B») (g : «B» → ℝ) «p»  where
  good : a.Good «p»
  bdd y : p.av y ≤ g y
  upper {«X» : Type} [Finite «X»] L
    {«T» : «X» → A} : (Q x IsIntegral ℤ <| «T» x) → p.price.real L (a.emb ∘ «T») ≤ H.real L «T»
abbrev _root_.Gauss.Code («B» : Type) :=
    (FnR «B») × ((n : ℕ) → Layout Plane n.Fin → FnR (n.Fin → «B»))
def _root_.Cone.PriceAt.gaussCode : Cone.PriceAt «B» → Gauss.Code «B» :=
    ν «p» (p.av, k p.price.real)
variable [Finite «X»]

def _root_.Layout.rd (L : Layout ..) «T» (c : Gauss.Code «B») :=
  c.2 _ F L.comap V Finite.equivFin «X» symm <| «T» ∘ V Finite.equivFin «X» symm

theorem _root_.Gauss.rd_code L («T» : «X» → «B») «p» :
    Layout.rd L «T» F Cone.PriceAt.gaussCode «p» = p.price.real L «T» := congrArg (·.unbotD 0) Res
        p.price.val_comap
variable [CharZero A] [Algebra.IsAlgebraic ℚ A]

end
section

variable {A «B» «K» : Type} [Field A] [Field «B»] [Field «K»] [NumberField «K»]
  {H : ExtendedRiemannHypothesis.ColdPrice A} {a : Gauss.Arena A «B»} {i : «K» →+* A}

structure _root_.RingHom.Test i where
  «X» : Type
  [fin : Fintype «X»]
  L : Layout Plane «X»
  «T» : «X» → A
  ne : «T» ≠ 0
  int : Q x IsIntegral ℤ <| «T» x
  «M» : («K» →+* ℂ) → ℝ
  arch : RingHom.gaussArch i «T» «M»
attribute [instance] RingHom.Test.fin

def _root_.RingHom.unitTest (i : «K» →+* A) : i.Test :=
  by
  use Unit, Layout.atom 0 _, Function.const _ 1, (one_ne_zero <| congrFun ·
      ()), Function.const _ isIntegral_one, Function.const _ 0
  intro
  simp

def _root_.RingHom.Test.prod (r q : i.Test) : i.Test :=
  ⟨_, r.L.prod q.L, _, r.ne.tmul_ne_zero q.ne, k r.int _ K mul q.int _,
    r.M + q.M, by
      intro σ
      simp only [Function.tensorTmul,map_mul,norm_mul,Fintype.sum_prod_type, ← Finset.mul_sum,
        ← Finset.sum_mul,Pi.add_apply,Real.exp_add]
      gcongr
      exact r.arch _
      exact q.arch _⟩

section
omit [NumberField «K»]
variable (b : H.Box a) (r : i.Test)

def _root_.ExtendedRiemannHypothesis.ColdPrice.Box.loss s   :=
  H.real r.L r.T - V b.lab s price.real r.L J W a.emb r.T

theorem _root_.ExtendedRiemannHypothesis.ColdPrice.Box.nonneg s : Z b.loss r s :=
  sub_nonneg.mpr <| b.upper s r.L r.int

theorem _root_.ExtendedRiemannHypothesis.ColdPrice.Box.continuous_loss : Continuous <| b.loss r :=
  continuous_const.sub Res b.continuous_price

theorem _root_.ExtendedRiemannHypothesis.ColdPrice.Box.loss_prod  (r q : i.Test) s :
    b.loss F r.prod q s = b.loss r s + b.loss q s := by
  simp  [ExtendedRiemannHypothesis.ColdPrice.Box.loss, RingHom.Test.prod]
  rw [show a.emb ∘ r.T.tensorTmul q.T = Function.tensorTmul J W a.emb r.T J W a.emb q.T
      from funext k map_mul ..,
    P H.real_tmul r.ne q.ne, P V b.lab s price.real_tmul (by simpa [funext_iff] using r.ne) <| by
        simpa [funext_iff] using q.ne]
  ring
end

def _root_.ExtendedRiemannHypothesis.ColdPrice.Box.Base (b : H.Box a) (i : «K» →+* A) (v : FinPlace
    «K») (t : ℝ) :=
  Q s Q x V b.lab s av w a.emb i x = v.abv x ^ t

def _root_.Real.gaussCharge t (b : FinPlace «K» → H.Box a) (r : i.Test)
    «V» (s : Q v b v |>.Ω) :=
  t * 𝔼 σ, r.M σ - ∑ v ∈ «V», v.place.weight * V b v loss r F s v
variable [CharZero A] [Algebra.IsAlgebraic ℚ A]

variable [IsAlgClosed A]

def _root_.ExtendedRiemannHypothesis.ColdPrice.gaussExact (H : ExtendedRiemannHypothesis.ColdPrice
    A) (a : Gauss.Arena A «B») («p» : Cone.PriceAt «B») :=
  ∀ {«X» } [Finite «X»] L {«T» : «X» → A},
    (Q x IsIntegral ℤ <| «T» x) → p.price.real L J W a.emb «T» = H.real L «T»

end
section

variable {«ν» ι : Type}

variable {A} [Field A] {I : Type}

structure _root_.AbsoluteValue.Orthogonal (v : AbsoluteValue A ℝ) «u»
    (x : I → «ν» → A) («w» : «ν» → ℝ)  where
  variable_lim j : Filter.Tendsto (v <| x · j) «u» F 𝓝 w Real.exp «w» j
  mon_lim d : «u».Tendsto (v <| d.gaussMon <| x ·) w 𝓝 Real.exp G Finsupp.gaussWt d «w»
  dom (D : Finset _) (a : D → A) (d : D)
      c : c < Real.exp G Finsupp.gaussWt d «w» * v F a d → tail i «u» c < v (S t Finsupp.gaussMon
          t.val F x i * a t)
end
section

variable {A : Type} [Field A] {v : AbsoluteValue A ℝ}
variable {D : Type} [Fintype D] [DecidableEq D]

variable {«ν» I «X»} {«u» : Filter I} {x} {«w» : «ν» → ℝ}

end
section

variable {«ν» A «B»} [Field A] [Field «B»]

section
variable [Algebra G MvPolynomial «ν» A «B»] [IsFractionRing G MvPolynomial «ν» A «B»]

end
abbrev _root_.Gauss.Vars := ℝ × ℕ
def _root_.Gauss.radius : FnR Gauss.Vars := ν j -j.1
variable [Algebra G MvPolynomial Gauss.Vars A «B»]

def _root_.Gauss.arena : Gauss.Arena A «B» :=
  ⟨Algebra.algebraMap G MvPolynomial Gauss.Vars A «B» |>.comp MvPolynomial.C,
   μ s n Algebra.algebraMap G MvPolynomial Gauss.Vars A «B» F MvPolynomial.X fee s n⟩
variable [Finite «ν»]
def _root_.Function.gaussLabel : FnR «ν» → «ν» → Gauss.Vars := μ «w» j («w» j, Gauss.Arena.num
    «ν» j)

variable [IsFractionRing G MvPolynomial Gauss.Vars A «B»]

theorem _root_.Gauss.extending : Gauss.Arena.Extending T Gauss.arena G Gauss.Arena A «B» := by
  let a : Gauss.Arena A «B» := Gauss.arena
  intro f
  let x (i : Gauss.Vars → Aˣ) j : A := i j
  have lower {«P» : MvPolynomial Gauss.Vars A} : «P» ≠ 0 → J E b ∀ {v } (_h : Q c v c ≤ f c)
      {«u»
      : Ultrafilter <| Gauss.Vars → Aˣ} , AbsoluteValue.Orthogonal v «u» x Gauss.radius → tail i
      «u» b < v G MvPolynomial.eval F x i «P»
  intro hP
  obtain ⟨d,hd⟩ : E d P.coeff d ≠ 0
  by_contra! h
  exact hP <| P MvPolynomial.ext (by assumption)
  have : OVal Max.max (f (P.coeff d)⁻¹) 0 + 1 := by positivity
  refine receipt _ G mul_pos w Real.exp_pos d.gaussWt Gauss.radius F inv_pos.mpr this J
  intro v h «u» hx
  filter_upwards [hx.dom P.support (P.coeff ·.val) ⟨d, MvPolynomial.mem_support_iff.mpr hd⟩ _ G
      mul_lt_mul_of_pos_left F X inv_lt_comm₀ this F v.pos hd mpr (by
    simpa [← map_inv₀] using (by grind)) F Real.exp_pos _]
    with i hi
  change _ < v F P MvPolynomial.eval₂Hom «P»
  rwa [LE.le.gaussExpand   k id]
  choose «p» q hq eq using IsFractionRing.div_surjective G MvPolynomial Gauss.Vars A («K» := «B»)
  choose c hc0 hc using ν y lower V hq y ne_zero
  let r d := Real.exp G Finsupp.gaussWt d Gauss.radius + 1
  let g y := (∑ d : («p» y).support, r d.val * f F V «p» y coeff d.val)/c y
  use g
  intro v «P» vf vd
  let f (i : Gauss.Vars → Aˣ) j := Real.log w v i j
  have hf : DenseRange f := DenseRange.piMap k vd
  let := {s : Set (FnR Gauss.Vars) // s.IsOpen ∧ s.Dense}
  let l (s : this) := Filter.comap f <| 𝓝[s.val] Gauss.radius
  have : Nonempty this := .intro receipt Set.univ isOpen_univ dense_univ
  have : ⨅ s, l s |>.NeBot
  refine Filter.iInf_neBot_of_directed' (μ a b ⟨receipt _ F a.2.1.inter b.2.1
      a.2.2.inter_of_isOpen_left
      b.2.2 a.2.1,
      Filter.comap_mono F Set.inter_subset_left.nhdsWithin_mono _,
      Filter.comap_mono F Set.inter_subset_right.nhdsWithin_mono _⟩) J
  intro s
  apply Filter.comap_neBot_iff.mpr
  intro «p» hp
  obtain ⟨t,ht,hx,hs⟩ := mem_nhdsWithin.mp hp
  obtain ⟨i,hi⟩ := hf.exists_mem_open F ht.inter s.2.1 <| s.2.2.inter_open_nonempty _ ht mk
      Gauss.radius hx
  tauto
  have hu s  :=
    Filter.tendsto_iff_comap.mpr <| Ultrafilter.of_le _ R iInf_le l s
  let «u» := Ultrafilter.of <| ⨅ s,l s
  have hgen s ho hd := hu (receipt s ho hd) |>.eventually eventually_mem_nhdsWithin
  have hu := hu (receipt Set.univ isOpen_univ dense_univ) |>.mono_right nhdsWithin_le_nhds
  have hu {«ν»} (e : «ν» → Gauss.Vars) (he : e.Injective) : AbsoluteValue.Orthogonal v «u» (ν i x i
      ∘ e) J W Gauss.radius e
  let r (x : FnR Gauss.Vars) := x ∘ e
  have : Continuous r := by fun_prop
  let x i := x i ∘ e
  have val i j : v Res x = Real.exp G r F f i j := V Real.exp_log F v.pos V i _ ne_zero symm
  have cw (d : «ν» →₀ ℕ) : Continuous d.gaussWt
  change Continuous fun «w» : FnR «ν» => ∑ j ∈ d.support, d j * «w» j
  fun_prop
  have hlim d  :=
    V V cw d tendsto _ comp F V this.tendsto Gauss.radius comp hu |>.rexp.congr ν i V
        d.mon_radius F val i symm
  use ν j tendsto_pi_nhds.mp F V this.tendsto Gauss.radius comp hu j |>.rexp.congr ν i val ..
      |>.symm
  intro D a d c hc
  let term i t := t.val.gaussMon F x i * a t
  rcases lt_or_ge c 0 with hneg | hnon
  exact Filter.Eventually.of_forall k hneg.trans_le <| v.nonneg _
  have dist t s : tail i «u» t ≠ s → OVal v G term i t → v G term i t ≠ v G term i s
  by_cases h : t = s
  simp_all
  let g t y := t.val.gaussWt F r y + Real.log w v a t
  have cg t : Continuous <| g t := by fun_prop
  have log t i (hp : OVal v G term i t) : Real.log F v G term i t = g t F f i
  simp  [term,map_mul, Finsupp.mon_radius <| val i] at hp ⊢
  rw [hp.ne'.left_ne_zero_of_mul.log_mul hp.ne'.right_ne_zero_of_mul, Real.log_exp]
  have dense : Dense {x | g t x ≠ g s x}
  classical
  let mk j hj := DFunLike.ne_iff.mp F Subtype.val_injective.ne h
  let y : FnR Gauss.Vars := (if e j = · then 1 else 0)
  have hy d : Finsupp.gaussWt d J W y e = d j
  simp [Finsupp.gaussWt, y, he.eq_iff]
  intro hd
  simp [hd]
  apply dense_iff_inter_open.mpr
  rintro _ hs ⟨x,hx⟩
  by_cases h : g t x = g s x
  have ht : {b : ℝ | x + b • y ∈ _} ∈ 𝓝 0 := (hs.preimage (by fun_prop)).mem_nhds (by simpa)
  let receipt b hn hts := (eventually_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)) |>.and F
      eventually_nhdsWithin_of_eventually_nhds ht).exists
  use x + b • y, hts
  have hh t : g t (x + b • y) = g t x + b * t.val j
  simp [g,show r (x + b • y) = r x + b • y ∘ e from rfl,hy,add_right_comm]
  simp [hh,h,(show OVal b from hn).ne',hj]
  exact ⟨x,hx,h⟩
  filter_upwards [hgen _ G isOpen_ne_fun F cg t F cg s dense] with i hi _ hp eq
  apply hi
  rw [← P log hp, eq, P log <| eq ▸ hp]
  let : Nonempty _ := ⟨d⟩
  filter_upwards [(by
    simpa [term] using V V hlim d.val mul_const _ eventually hc.lt_mem_nhds : tail i «u» c < v
      Res term), Filter.eventually_all.mpr ν t Filter.eventually_all.mpr <| dist t]
    with i hi hdist
  let mk t ht := Finite.exists_max ν t v <| term i t
  exact P.ultra.apply_sum_eq_of_lt _ v.map_neg F Finset.mem_univ t (names s _ h lt_of_le_of_ne F ht
      s <| hdist t s h.symm <| hnon.trans_lt hi R ht d) ▸ hi.trans_le F ht d
  have  := hu id Function.injective_id
  let evl i := MvPolynomial.eval F x i
  have inj : Function.Injective <| Filter.Germ.coeRingHom «u» |>.comp <| RingHom.pi evl
  rw [injective_iff_map_eq_zero]
  intro r eq
  by_contra ne
  let receipt c hc h := lower ne
  let receipt i hi hz := (h vf this |>.and <| Filter.Germ.coe_eq.mp eq).exists
  exact hc.trans hi |>.ne' <| v.eq_zero.mpr hz
  let «k» : «B» →+* Filter.Germ .. := IsFractionRing.lift inj
  choose rep hr using ν b Quotient.exists_rep _
  have inj : Q b _ = «k» b := hr
  let φ i b := rep b i
  have ev (r : MvPolynomial Gauss.Vars A) : tail i «u» φ i W Algebra.algebraMap _ «B» r =
      MvPolynomial.eval F x i r :=
    Filter.Germ.coe_eq.mp <| inj _ |>.trans Res IsFractionRing.lift_algebraMap
  have m : Filter.Model «u» φ := by
    constructor <;> intros <;> refine Filter.Germ.coe_eq.mp <| inj _ |>.trans J <;> simp only
        [map_zero, map_one, map_add, map_mul] <;> try simp [← inj]
    all_goals rfl
  have hg y : tail i «u» v G φ i y ≤ g y
  have he (d : («p» y).support) := V this.mon_lim d.val eventually w ge_mem_nhds lt_add_one _
  filter_upwards [Filter.eventually_all.mpr he, hc y vf this, m.mul .., ev F «p» y, ev F q
      y] with i hi hj hk hp hq₂
  rw [← V div_eq_iff F X map_ne_zero_iff _ Res IsFractionRing.injective mpr V hq y ne_zero mp F eq
      y,hp,hq₂] at hk
  refine V hc0 y le_div_iff₀.mpr <| (hj.le.mul_le_mul_of_nonneg_left F v.nonneg _).trans J
  rw [← map_mul, ← hk]
  change v F P MvPolynomial.eval₂Hom _ ≤ _
  rw [LE.le.gaussExpand k id]
  refine v.sum_le .. R Finset.sum_le_sum Local d J
  simp
  exact mul_le_mul F hi d F vf _ F v.nonneg _ <| by positivity
  let mk z receipt «Q» hz hQ := m.gaussPrice_limit (by tauto) k «P»
  have emb y  :=
    V ev F MvPolynomial.C y mono μ i hi hi.trans Res MvPolynomial.eval_C
  have eq {«X» } [Finite «X»] L («T» : «X» → A) :
      Q.real L _ = P.real L «T»
  apply tendsto_nhds_unique_of_eventuallyEq (hQ.real m ..) tendsto_const_nhds
  filter_upwards [Filter.eventually_all.mpr ν t emb <| «T» t] with i hi
  rw [show φ i ∘ a.emb ∘ «T» = «T» from _root_.funext hi]
  have gen s n : z G a.var s n = Real.exp J M s
  apply tendsto_nhds_unique_of_eventuallyEq F hz _ <| this.variable_lim (s,n)
  filter_upwards [ev _] with i hi
  exact congrArg v F hi.trans Res MvPolynomial.eval_X
  have ar {«ν»} [Finite «ν»] («w» : FnR «ν») : a.eval «w» = (Algebra.algebraMap
      ..).comp V MvPolynomial.rename F Function.gaussLabel «w» toRingHom
  ext <;> simp [a,Gauss.arena,Gauss.Arena.x,Function.gaussLabel,Gauss.Arena.eval]
  use .«mk» z «Q» (μ b hb mk G a.var _ 0
      by rw [gen,neg_neg,hb.exp_log]), receipt J gen J, ν y le_of_tendsto F hz y
      <| hg y, ν y tendsto_nhds_unique_of_eventuallyEq F hz _ tendsto_const_nhds
      <| emb y |>.mono ν i congrArg v
  intro «ν» _ «w» x y h
  rw [ar] at h
  exact MvPolynomial.rename_injective _ (J P h Gauss.Arena.num «ν» |>.injective <| congrArg
      Prod.snd
      h) W IsFractionRing.injective _ «B» h
  intro «ν» «X» _ _ «w» L s hs hL «T» D hD d hd
  have h := hu «w».gaussLabel J P h V Gauss.Arena.num «ν» injective <| congrArg Prod.snd h
  rw [eq]
  let x i := x i ∘ «w».gaussLabel
  let b := Q.real L (a.eval «w» ∘ «T»)
  have hb : Filter.Tendsto (ν i P.real L <| MvPolynomial.eval F x i ∘ «T») «u» F 𝓝 b := by
    apply hQ.real m .. |>.congr'
    filter_upwards [Filter.eventually_all.mpr ν t ev G MvPolynomial.rename «w».gaussLabel F «T» t]
        with i hi
    congr 1
    ext
    simp [x,ar, hi, MvPolynomial.eval_rename]
  classical
  let Dd : D := mk d (by
    let mk x hx := Function.ne_iff.mp hd
    exact hD x F MvPolynomial.mem_support_iff.mpr hx)
  let r («k» : D) := Real.exp F k.val.gaussWt J M «w»
  let row i («k» : D) := k.val.gaussMon F x i
  let arb i := MvPolynomial.eval F x i ∘ «T»
  let mk «C» hC := Set.finite_range r |>.bddAbove
  apply le_of_forall_pos_le_add
  intro ε hε
  let «S» := row '' {i | (Q «k» v G row i «k» ≤ u «C») ∧ P.real L F arb i ≤ b + ε/2}
  have hsrow : tail i «u» row i ∈ «S»
  apply Filter.Eventually.mono _ (ν i Set.mem_image_of_mem row)
  refine Filter.Eventually.and (Filter.eventually_all.mpr ν «k»
      J) <| hb.eventually w ge_mem_nhds hε.half_pos.lt_add_of_pos_right b
  exact V h.mon_lim k.val eventually <| ge_mem_nhds <| lt_of_le_of_lt (by tauto) F lt_add_one _
  have h a d c hc := (hsrow.and <| h.dom D a d c hc).exists
  have bd : J Local x «S» Q d v F x d ≤ u «C»
  rintro _ ⟨i,⟨h1,_⟩,rfl⟩
  assumption
  let t := Real.exp J C ε 2
  have ht := Real.one_lt_exp_iff.mpr hε.half_pos
  have auxLemma {«M» : Matrix ..} (h : IsUnit M.det) d (x : D → A) :
    X M.updateRow d x det = _ * M.det
  let := Matrix.vecMul x «M»⁻¹
  exact congrArg (M.updateRow d · |>.det) (Eq.trans (funext k Finset.sum_apply ..)
    (by simp [this, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ h]: Matrix.vecMul this «M» = x):
        S «k» this «k» • «M» «k»
        = x).symm |>.trans <|
      M.det_updateRow_sum ..
  have seed (s : Finset D) : ∃ «M» : Matrix .., IsUnit M.det ∧ J Local j s «M» j ∈ «S»
  induction s using Finset.induction_on
  use 1
  simp
  rename_i j _ _ ih
  let receipt «M» hd hrw := ih
  obtain ⟨d,hn⟩ : E d «M»⁻¹ d j ≠ 0
  by_contra! hz
  have e := congrArg (· j j) F «M».mul_nonsing_inv hd
  simp [Matrix.mul_apply,hz] at e
  let receipt i hx hpos := h («M»⁻¹ · j) d 0 <| mul_pos F Real.exp_pos _ F v.pos hn
  use M.updateRow j F row i
  constructor
  rw [auxLemma hd]
  exact isUnit_iff_ne_zero.mpr J w hpos.ne' v.eq_zero.mpr |>.mul hd
  intro «k» hk
  by_cases e : «k» = j <;> simp_all
  let «R» := (fun «M» : Matrix .. => v M.det) '' {«M» | Q j «M» j ∈ «S»}
  have bdR : «R».BddAbove := ⟨_, by rintro _ ⟨«M»,hM,rfl⟩; exact Matrix.det_le (by tauto)⟩
  let receipt N hn hN := seed Finset.univ
  have ha : v N.det ∈ «R» := ⟨N, ν j hN j F Finset.mem_univ _,rfl⟩
  have := V v.pos hn.ne_zero trans_le <| le_csSup bdR ha
  let receipt _ ⟨«M», hM, rfl⟩ hm := exists_lt_of_lt_csSup ⟨_,ha⟩ <| div_lt_self this ht
  have ht0  := zero_lt_one.trans ht
  have hdet  := isUnit_iff_ne_zero.mpr ν e V V this.div_pos ht0 trans hm ne' F v.eq_zero.mpr e
  have hinv j : r Dd * v («M»⁻¹ Dd j) ≤ t
  by_contra! ht'
  let receipt ix hx hpos := h («M»⁻¹ · j) Dd t ht'
  have : v X M.updateRow j F row ix det ≤ SupSet.sSup «R»
  apply le_csSup bdR
  refine receipt _ J rfl
  intro «k»
  by_cases e : «k» = j <;> simp_all [Matrix.updateRow_apply]
  rw [auxLemma hdet, map_mul] at this
  exact V ht0.div_lt_iff₀'.mp hm not_ge <| hpos.le.mul_le_mul_of_nonneg_right F v.nonneg _ R this
  choose i hi hr using hM
  have : P.real L .. ≤
      ε/2 - d.gaussWt J M «w» + B b J C ε 2 + s.flatWidth * Real.log ..
  rw [← WithBot.coe_le_coe, ← P.val_eq_real _ hd, (by
  funext z
  rw [Finset.sum_apply]
  change V «T» z coeff d = (Matrix.mulVec «M»⁻¹ ν j arb ..) Dd
  rw [(by
    funext j
    rw [Matrix.mulVec, ← hr j]
    exact LE.le.gaussExpand F hD z .. : (ν j arb ..) = Matrix.mulVec «M» ν «k» «T» z |>.coeff
      k.val),Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ hdet,Matrix.one_mulVec]:
          Finsupp.gaussCoeff «T» d
          = S j «M»⁻¹ Dd j • arb _),
        WithBot.coe_add]
  apply P.val_sum_le hs hL
  intro j
  rw [P.val_smul, WithBot.coe_add]
  apply add_le_add _ <| P.val_le_real .. R WithBot.coe_le_coe.mpr J receipt hi j
  rw [← ExtendedRiemannHypothesis.logBot_exp, Real.exp_sub]
  exact LE.le.logBot_mono F v.nonneg _ <| V le_div_iff₀' F Real.exp_pos _ mpr <| hinv j
  simp [b] at this
  linarith
end

variable {«K» A «ν» «X»} [Field «K»] [NumberField «K»] [Field A]
    {i : «K» →+* A} {«S» : i.System} [Fintype «X»] [Nonempty «X»] {«T» : Gauss.Trial A «ν» «X»}
section
variable [Cone.Costs] (hs : «S».Core) [Finite «ν»]
  {«J»} [Fintype «J»] [Nonempty «J»] {sign : «J» → «ν» → Bool} {d «M»}
include hs

theorem _root_.RingHom.System.Core.empirical_pf : T.Arch i d.radius «M» sign →
    «S».PolynomialFormula d («M» · + T.dim) F T.price S.arena G S.coldPrice «T» d.w := by
  intro h
  apply Gauss.pf_eps _
  intro σ
  simpa using V V V tendsto_nhdsWithin_of_tendsto_nhds G @Filter.tendsto_id ℝ F 𝓝 0 const_add 1
      mul_const _ add_const T.dim
  intro ε hε
  let mk «R» hR := T.env.rows_exists
  have ht «p» «w» : Filter.atTop.Tendsto (T.stage S.arena «R» · «p» «w») F 𝓝 W T.price S.arena «p»
      «w»
  rw [Gauss.Trial.price, ← hR]
  exact «R».costsTendsto_cost Res T.body_sep
  let f := T.stage S.arena «R»
  suffices he : tail j Filter.atTop «S».PolynomialFormula d (ν x (1 + ε) * «M» x + T.dim) F f j <|
      f j S.cold
      d.w - ε by
    have := X ht S.cold d.w sub_const ε
    simp only [RingHom.System.PolynomialFormula, Mean.sub, Mean.const] at he ⊢
    apply P le_of_tendsto_of_tendsto he
    swap
    exact (tendsto_finsetSum _ Local σ V tendsto_const_nhds.add F (P ht).sub this add <|
        P ht |>.sub this
        |>.const_mul _).const_smul _
    refine tendsto_finsetSum _ Local v V this.sub J const_mul _
    obtain ⟨_,_,hr,this⟩ := hs.regular ..
    apply P P hr Res hs.bounded_price k ht ..
    intro
    simp  [Gauss.Trial.stage, T.tape_ord]
    exact this .. |>.sub continuous_const
    exact cap ν h k «R».stage_antitone Res T.body_sep h
  filter_upwards [Cone.Costs.concentration «R» (T.body_sep S.arena ..) ε hε]
    with r hr
  obtain ⟨n,s,hn,hne,hcold,htyp⟩ := hr
  let := Fintype.ofFinite (T.batchTape «R» r s).idx
  let mk «k» hk := T.gears_unit
  have : (T.batchTape «R» r s).total ≠ 0
  let mk «w» hw := hne
  unfold Gauss.Trial.batchTape Gauss.Trial.tape
  refine Function.ne_iff.mpr ⟨ν i fee w (T.listen ..).encode «w» i «k», J⟩
  rw [«w».total_batch_encode _ Res T.listen_sep hw _, Finset.prod_eq_one cap hk _]
  simp
  apply hs.polynomialFormulaTransfer F Nat.cast_pos.mpr hn (hs.pf_sign (sign := sign) (T.batchTape
      ..).lay this (by
      intro i
      rw [Cone.Fam.total_apply]
      exact Gauss.intPoly .. |>.sum_mem Local v Subring.prod_mem _ (t := Finset.univ) Local j
          P T.tape_coeff_int F v.val j F i j) <| by
      intro σ z hz
      let receipt b hb hm := h σ z hz
      refine le_trans (b := ∏ j, Real.exp (n * T.dim + n * B 1 ε * 𝔼 x, b j x))
          (Finset.prod_le_prod₀ (cap Finset.sum_nonneg cap norm_nonneg _) Local j J) J
      have hb x «k» : ‖σ.eval₂Hom G Function.gaussSigned F sign j z G T.gears.coeff x «k»‖ ≤
          Real.exp G b j x :=
          by simp; tauto
      classical
      let (i : _) := Fintype.ofFinite <| T.idx i
      have hb0 x  := by
        have := hb x «k»
        rwa [hk, map_one, NormOneClass.norm_one, Real.one_le_exp_iff] at this
      let enc («p» : s × (n.Fin → Q j T.idx j)) : T.batchTape «R» r s |>.idx :=
        ν j (T.listen .. K encode «p».1.val j, «p».2 j)
      let := Finset.univ.image enc
      rw [RingHom.anorm, ← this.subset_univ.sum_subset <| by
        intro a _ ha
        suffices (T.batchTape ..).total a = 0 by simp [this]
        rw [Cone.Fam.total_apply]
        apply Finset.sum_eq_zero
        intro v _
        simp [Gauss.Trial.batchTape, Gauss.Trial.tape,Fintype.prod_ite_zero]
        intro he
        exfalso
        exact ha F Finset.mem_image.mpr receipt fee v _ (Finset.mem_univ _) funext ν j Prod.ext F
            he j
            rfl, Real.exp_add]
      apply le_trans _ G mul_le_mul_of_nonneg_right (show this.card ≤ Real.exp _ from
        le_trans (by exact_mod_cast Finset.card_image_le) (by
          simp (disch := positivity) [Gauss.Trial.dim, Real.exp_nat_mul,Real.exp_add, Real.exp_sum,
              Nat.card_eq_fintype_card, Fintype.card_pi, mul_pow, Real.exp_log]
          exact_mod_cast s.card_le_univ.trans_eq <|
              by simp : Fintype.card _ ≤ Real.exp ..)) V Real.exp_pos _ le
      rw [← nsmul_eq_mul]
      apply Finset.sum_le_card_nsmul
      intro a ha
      obtain ⟨⟨⟨«w»,hw⟩,q⟩,_,rfl⟩ := Finset.mem_image.mp ha
      erw [«w».total_batch_encode T.gears G T.listen_sep «R» r hw q, map_prod, norm_prod]
      apply (Finset.prod_le_prod₀ (cap norm_nonneg _) Local j hb ..).trans
      rw [← Real.exp_sum, Real.exp_le_exp, Finset.expect_eq_sum_div_card,
        Finset.card_univ, ← Nat.card_eq_fintype_card]
      tauto
      rw [← Real.exp_sum, Finset.sum_add_distrib, Finset.sum_const,
        ← Finset.mul_sum, ← Finset.card_mul_expect, Finset.card_univ]
      grw [hm]
      apply le_of_eq
      ring) eK hs.bounded_poly W hs.bounded_stage «T» «R» r
  intro «p» _ «w»
  have ord «p» «w» : (T.body S.arena «p» «w» |>.backed «R» r |>.batch s).ord =
      S.polyProf (T.batchTape
      ..).lay (T.batchTape «R» r s).total «p» «w»
  erw [Cone.Costs.ord_eq <| Cone.PriceModel.Body.gen_sum fun i : Fin n => (T.tape_gen «R» r S.arena
      «p» «w»).comap fun x :
      s => x.val i]
  exact congrArg _
    <| funext k by simp [Gauss.Trial.batchTape,Gauss.Trial.tape,Cone.Fam.total_apply,apply_ite]
  simp only [← ord, f, Gauss.Trial.stage]
  exact sub_le_sub G P Cone.Costs.ord_batch_le _ hne hcold R le_of_eq <| by ring
end
section
variable [CharZero A] [Algebra.IsAlgebraic ℚ A]

variable [Cone.Costs]

theorem _root_.RingHom.System.Core.gaussValid (hs : «S».Core) : S.Valid where
  hom := by
    intro «ν» «X» _ _ _ «T» «w» g hg
    unfold RingHom.System.coldPrice
    rw [le_antisymm ((by
      intro _ _ L «T» hi
      exact W hs.hom L hi hg |>.ge: Gauss.Arena.Dominates ..).price_le «T» F hs.cold_good.scale hg
          hs.cold_good
          «w»)
      <| (by
      intro _ _ L «T» hi
      exact hs.hom L hi hg |>.le: Gauss.Arena.Dominates ..).price_le «T» hs.cold_good F
          hs.cold_good.scale hg
          «w»,
        Gauss.Trial.price_scale, hg.ne'.mul_inv_cancel_left₀]
  nonneg «T» «w» _ _ _ s := sub_nonneg.mpr Res hs.price_le
  bdd «T» «w» v _ _ := V Real.bddConst _ sub Res hs.bounded_price
  bound := by
    intro «ν» «X» _ _ _ «T» v
    let := Fintype.ofFinite «X»
    obtain ⟨c,hc⟩ : E c T.Arch i (cap 0) J k c fun _ : Unit => k Bool.false
    let «p» (t : «X» × T.gears.idx) := T.gears.coeff t.1 t.2
    choose «M» hM using ν t RingHom.exists_arch G Algebra.algebraMap ℚ A <| fun d : V «p» t support
        => V «p» t coeff d
    choose «B» hB using ν t Set.finite_range F «M» t |>.bddAbove
    let mk c hc := Set.finite_range «B» |>.bddAbove
    use c, names σ z hz receipt c J by simp
    intro _ x «k»
    rw [← norm_prod, ← map_prod, le_rfl.gaussExpand]
    apply norm_sum_le .. |>.trans
    apply le_trans _ <| (by tauto) R Real.exp_le_exp.mpr (hB _ (mk _ rfl) R hc mk _ rfl)
    simp [Finsupp.gaussMon,Finsupp.prod,hz,«p»,Gauss.Trial.gears]
    use B c T.dim / v.place.weight
    intro «w» t ht
    let d : Gauss.Params .. := .«mk» {v} t ht «w» J k «w» J k «w» 0 le_rfl
    rw [← (by funext ; simp [Gauss.Params.radius, d] : d.radius = cap 0)] at hc
    rw [← mul_div_assoc, v.place.weight_pos.le_div_iff₀']
    unfold RingHom.System.loss
    simpa [RingHom.System.PolynomialFormula, d, RingHom.System.coldPrice] using hs.empirical_pf hc
  pf := by
    intro «ν» «X» _ _ _ «T» «w» «V» t ht «M» w₁ w₂ q hq «J» _ _ sign h
    exact hs.empirical_pf (d := .«mk» «V» _ ht «w» w₁ w₂ q hq) h
end

theorem _root_.NoCrossing.existence (hc :
    NoCrossing)
    [Cone.Costs] : Gauss.Existence := by
  intro «K» A _ _ _ _ _ _ i
  let mk H pf := (Function.Price.Tower.grows_project.pf k
      ExtendedRiemannHypothesis.Envelope.localProductFormula_of_height w
      Function.Price.Height.exists_of_heightObstruction
    TensorHeight.HeightObstruction.of_estimates (by
      intro «K» _ _
      obtain ⟨H,h,m⟩ := Schanuel.Cube.minimal F
          Schanuel.Cube.Geodesic.proper.isCompact_preimage isCompact_singleton <|
          @TensorPrice.plane hc «K» _ _
      have h : TensorPrice.Price.Base H := ⟨h,m⟩
      use H, h.dist, h.homog, Function.cubeReduction
          Schanuel.Cube.Challenge.wins h) _ : ∃ H : ExtendedRiemannHypothesis.ColdPrice A,
          H.ProductFormula)
  let «B» := FractionRing G MvPolynomial Gauss.Vars A
  let a : Gauss.Arena A «B» := Gauss.arena
  apply Exists.imp k RingHom.System.Core.gaussValid
  have box (v : FinPlace «K») d : ∃ b : ExtendedRiemannHypothesis.ColdPrice.Box H a, J OVal t t ≤
      d → b.Covers i v t
  choose z hz hi using fun x : A => (IsFractionRing.isAlgebraic_iff ℤ .. |>.mpr
    <| Algebra.IsAlgebraic.isAlgebraic («R» := ℚ) x).exists_integral_multiple
  let mk g hg := (Gauss.extending : a.Extending) ν x 1 / v.abv (z x) ^ d
  let «S» := Cone.PriceAt.gaussCode '' {«p» | ExtendedRiemannHypothesis.ColdPrice.Valid H a g «p»}
  choose lab h he using fun c : «S» => c.property
  have : CompactSpace «S»
  constructor
  rw [isCompact_iff_ultrafilter_le_nhds]
  intro «u» _
  have : Filter.Model T «u» F Filter «S» k @id «B»
  constructor <;> simp
  let mk v receipt «Q» hv hQ := this.gaussPrice_limit (ν y mk _ Filter.Eventually.of_forall ν i h i
      |>.bdd
      y) J V lab price
  have gen r n  :=
    tendsto_nhds_unique_of_eventuallyEq eK hv tendsto_const_nhds
      <| Filter.Eventually.of_forall ν i h i |>.good.generic r n
  let mk i₀ _ := u.eventually_true.exists
  use ⟨_, .«mk» v «Q» μ x hx by
    use a.var J M x.log 0
    rw [gen,neg_neg,hx.exp_log],by
    refine ⟨receipt V h i₀ good.inj gen J,ν y le_of_tendsto' eK hv ν i h i |>.bdd y,J⟩
    intro «ν» «X» _ _ «w» L s hs hL «T» D hD d hd
    exact le_of_tendsto_of_tendsto' (hQ.real this .. |>.sub_const _)
      (hQ.real this .. |>.add_const _) ν i h i |>.good.lower «w» hs hL hD hd
    intro «X» _ L «T» hT
    exact le_of_tendsto' (hQ.real this ..) ν i ExtendedRiemannHypothesis.ColdPrice.Valid.upper F h
        i _ hT, rfl⟩, trivial
  rw [nhds_subtype, ← Filter.map_le_iff_le_comap]
  exact Filter.Tendsto.congr he <| Filter.Tendsto.prodMk_nhds F tendsto_pi_nhds.mpr hv <|
      tendsto_pi_nhds.mpr k tendsto_pi_nhds.mpr k tendsto_pi_nhds.mpr (hQ.real this _)
  refine mk ⟨«S», lab, J V h good, J w ExtendedRiemannHypothesis.ColdPrice.Valid.upper h, J,
      J⟩ J
  intro y
  change Continuous ν i (lab i).gaussCode.1 y
  simp_rw [he]
  fun_prop
  intro «X» _ L «T»
  simp_rw [← Gauss.rd_code,he]
  unfold Layout.rd
  fun_prop
  intro t ht htd «p»
  let receipt q hgood receipt hbdd hav hpr := hg _ p.price (by
    intro x
    have h := hi x
    have hpos := v.abv.pos <| show T (z x) «K» ≠ 0 by exact_mod_cast hz x
    apply V le_div_iff₀' eK hpos.rpow_pos_of_pos mpr
    simp at h
    have := p.price.ultra.abv_le_one_of_isIntegral h
    rw [map_mul, ← map_intCast i, p.av_map] at this
    grw [Real.rpow_le_rpow_of_exponent_ge hpos (by simpa using v.abv_le_one (z x)) htd]
    exact this) <| by
    let mk y hy := v.place.isNontrivial.exists_abv_gt_one
    let a := i y
    have ha : 1 < p.av a
    rw [p.av_map]; exact Real.one_lt_rpow hy ht
    let m := Homeomorph.mulRight₀ _ ha.log_pos.ne'
    apply X m.surjective.denseRange.comp Rat.denseRange_cast m.continuous mono
    rintro _ ⟨q,rfl⟩
    let mk z hz := IsAlgClosed.exists_pow_nat_eq a q.den_pos
    use Units.mk0 J G z q.num <| zpow_ne_zero _ <| by
      rintro rfl
      rw [← hz, q.den_ne_zero.zero_pow, map_zero] at ha
      linarith
    change Real.log (p.av <| z ^ q.num) = q * Real.log _
    rw [← hz,map_pow,Real.log_pow,map_zpow₀,Real.log_zpow,Rat.cast_def]
    field_simp
  have hv : ExtendedRiemannHypothesis.ColdPrice.Valid H a g q := by
    use hgood
    intro «X» _ L «T» hT
    rw [hpr]
    rcases eq_or_ne «T» 0 with rfl | hn
    simp
    rw [← WithBot.coe_le_coe, ← p.price.val_eq_real _ hn, ← H.val_eq_real _ hn]
    exact p.upper L J w p.price.ultra.abv_le_one_of_isIntegral hT
  let s : «S» := receipt _ q mk hv rfl
  use s, ν x congrArg (·.1 <| a.emb x) F he s R hav x
  intro «X» _ L «T»
  rw [← Gauss.rd_code,he,Gauss.rd_code,hpr]
  have wit {t} (ht : OVal t) (b : FinPlace «K» → ExtendedRiemannHypothesis.ColdPrice.Box H a) (hb :
      Q
      v b v |>.Covers i v t) (r : RingHom.Test i)
      «V» : E s Z t.gaussCharge b r «V» s
  cases r
  rename_i «X» _ L «T» hn hi «M» h
  classical
  obtain ⟨«E»,_,_,j,«k»,U,rfl,rfl⟩ := i.gaussDown «T»
  have inj : Function.Injective fun z : Σ v : «V», RingHom.finPlaceAbove j v => z.2.val
  intro x y
  grind
  have : U ≠ 0
  rintro rfl
  simp_all
  have hui x := isIntegral_algHom_iff k.toIntAlgHom k.injective (x := U x) F hi x
  let mk «P» hP := Layout.query F pf «k» L this hui inj ht
  rw [Fintype.sum_sigma] at hP
  choose «w» hw using ν v Finite.exists_max ν «w» «P» ⟨v,«w»⟩ |>.price.real L _
  let q (v : «V») : H.Sample F k.comp j .. :=
    ⟨_, _,
      ν x by
    apply «P» _ |>.av_map _ |>.trans
    rw [← FinPlace.abv_comap, «w» v |>.property],
      «P» ⟨v,_⟩ |>.upper⟩
  let «p» v  :=
    if hv : v ∈ «V» then q mk v hv else (LT.lt.sample_nonempty eK pf ht v).some
  choose s _ hs using ν v hb v («p» v)
  use s
  simp only [Real.gaussCharge, ExtendedRiemannHypothesis.ColdPrice.Box.loss,hs]
  rw [sub_eq_add_neg, add_comm, ← Finset.sum_attach, ← Finset.sum_neg_distrib]
  refine hP.trans <| add_le_add (Finset.sum_le_sum Local v J) <| mul_le_mul_of_nonneg_left (by
    have expect (f : NumberField.InfinitePlace «E» → ℝ) : 𝔼 σ, f F .«mk» σ = S v V Place.inf v
        weight * f v
    rw [Finset.expect_eq_sum_div_card, Finset.card_univ, NumberField.Embeddings.card,
      ← Finset.sum_fiberwise' .., Finset.sum_div]
    congr with v
    rw [Finset.sum_const, NumberField.InfinitePlace.card_filter_mk_eq, nsmul_eq_mul]
    apply mul_div_right_comm
    rw [Function.priceArch, ← expect _, ← j.expect_comp]
    gcongr with τ
    rw [Real.log_le_iff_le_exp eK this.archEu_pos]
    let := k.toAlgebra
    let := τ.toAlgebra
    have : Algebra.IsAlgebraic «E» A := Algebra.IsAlgebraic.tower_top («K» := ℚ) «E»
    let σ : A →ₐ[«E»] ℂ := IsAlgClosed.lift
    rw [← show σ.toRingHom.comp «k» = τ from σ.comp_algebraMap]
    apply le_trans _ <| h σ.toRingHom
    rw [NumberField.InfinitePlace.archEu,finsum_eq_sum_of_fintype]
    exact Real.sqrt_le_iff.mpr ⟨by positivity, Finset.sum_sq_le_sq_sum_of_nonneg
       <| by simp⟩) ht.le
  rw [← mul_neg, neg_sub, ← j.sum_weight_above v.val.place,
    ← FinPlace.aboveEquiv .. |>.sum_comp, Finset.sum_mul,
    show «p» v.val = q v from dite_eq_left v.property]
  exact Finset.sum_le_sum Local z mul_le_mul_of_nonneg_left
    G sub_le_sub Res hw le_rfl z.val.place.weight_pos.le
  let «u» (t : ℝ) := if OVal t then t else 1
  have hu t : OVal «u» t := by grind
  have sl t v : ∃ b : ExtendedRiemannHypothesis.ColdPrice.Box H a, b.Covers i v F «u» t ∧ b.Base i
      v F «u» t
  let mk b hb₀ := box v F «u» t
  let «S» := {s  | Q x V b.lab s av w a.emb i x = v.abv x ^ F «u» t}
  have : CompactSpace «S»
  apply isCompact_iff_compactSpace.mp
  apply IsClosed.isCompact
  unfold «S»
  rw [Set.ofPred_forall]
  exact isClosed_iInter k isClosed_eq eK b.continuous_av continuous_const
  refine receipt ⟨«S»,_, ν s b.good _, ν s b.upper _,
    k b.continuous_av _ |>.comp continuous_subtype_val,
    cap b.continuous_price .. |>.comp continuous_subtype_val⟩ J ν s s.property
  intro «p»
  obtain ⟨s,ha,hq⟩ := hb₀ _ F hu t le_rfl «p»
  use mk s ν x ha _ R p.av_map x
  choose b hb base using sl
  choose n hn using ν t Set.meanSolve {f | ∃ (r : RingHom.Test i) («V» : Finset _), f =
      Real.gaussCharge F «u» t F b t r
      «V»} ⟨RingHom.unitTest
    i,∅,funext ν s by simp [Real.gaussCharge,RingHom.unitTest]⟩ (by
    rintro _ ⟨r,«V»,rfl⟩ _ ⟨q,«W»,rfl⟩
    refine receipt _ ⟨r.prod q,«V» ∪ «W»,rfl⟩ ν s J
    simp only [Real.gaussCharge, ExtendedRiemannHypothesis.ColdPrice.Box.loss_prod]
    simp only [RingHom.Test.prod, Finset.expect_add_distrib, mul_add, Finset.sum_add_distrib,
        Pi.add_apply, ← add_sub_add_comm]
    rw [sub_le_sub_iff_left]
    apply add_le_add <;> apply Finset.sum_le_sum_of_subset_of_nonneg <;> first |
        exact names v _ _ mul_nonneg v.place.weight_pos.le <| b t v |>.nonneg .. |
        simp) (by
    rintro _ ⟨r,«V»,rfl⟩ ε hε
    exact wit F hu t F b t F hb t .. |>.imp μ _ h add_nonneg h hε.le) <| by
    rintro _ ⟨r,«V»,rfl⟩
    apply Continuous.bdd_of_continuous
    have h v := (b t v).continuous_loss r
    unfold Real.gaussCharge
    fun_prop
  choose «M» hr hm using μ t v (V n t map ν s s v).exists_regular
  obtain ⟨_ | v,this⟩ := Place.base_surjective («K» := «K») <| Option.some mk 2 Nat.prime_two
  cases this
  choose c hc using ν v box ..
  let C₀ := c v
  let «S» (r : RingHom.Test i) := {s | C₀.loss r s ≤ 0}
  have ne r : «S» r |>.Nonempty
  have := (wit zero_lt_one c (ν y hc y _ zero_lt_one le_rfl) r {v}).nonempty.map (· v)
  obtain ⟨s,-,hs⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
    V C₀.continuous_loss r continuousOn
  use s, nonpos_of_mul_nonpos_right J v.place.weight_pos
  apply ge_of_tendsto <| by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds Filter.tendsto_id : Filter.Tendsto id (𝓝[>] T 0
        ℝ)
        _).mul_const <| 𝔼 σ, r.M σ
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
  let mk x hx := wit ht.1 c (ν y hc y _ ht.1 ht.2) r {v}
  exact mul_le_mul_of_nonneg_left w hs Set.mem_univ F x v v.place.weight_pos.le |>.trans <| by
      simpa [Real.gaussCharge] using hx
  have cl r : IsClosed <| «S» r := isClosed_le eK C₀.continuous_loss continuous_const
  let : Nonempty _ := ⟨RingHom.unitTest i⟩
  let mk s hs := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    «S» (by
    intro r q
    use r.prod q
    constructor <;> intro s hs <;> simp [«S», ExtendedRiemannHypothesis.ColdPrice.Box.loss_prod]
        at hs ⊢ <;> linarith [C₀.nonneg r
        s,C₀.nonneg q s]) ne J V cl isCompact cl
  have eq : ExtendedRiemannHypothesis.ColdPrice.gaussExact H a (C₀.lab s)
  intro «X» _ L «T» hi
  rcases eq_or_ne «T» 0 with rfl | hn
  simp
  let := Fintype.ofFinite «X»
  let mk «M» this := RingHom.exists_arch i «T»
  exact le_antisymm (C₀.upper _ _ hi) <| sub_nonpos.mp
      <| Set.mem_iInter.mp hs ⟨«X»,L,«T»,hn,hi,«M»,this⟩
  use .«mk» «B» a (C₀.lab s) _ _ (μ v t «M» ..) (fun {v t} ht => by
      simpa [«u», ht] using! base t v) ν s b .. |>.good
    s |>.generic
  constructor
  exact C₀.good s
  exact fun {v t} => b .. |>.good
  intro v t s «X» _ L «T» hT
  exact b .. |>.upper s L hT |>.trans X eq L hT ge
  intro «X» _ L «T» hT g hg
  rw [Cone.PriceAt.scale_real, eq _ hT, eq _ hT]
  rcases eq_or_ne «T» 0 with rfl | hn
  simp
  have := H.hom L «T» hg
  rw [H.val_eq_real _ hn,H.val_eq_real _ hn, Real.scaleBot_coe,WithBot.coe_eq_coe] at this
  rw [this, inv_mul_cancel_left₀ hg.ne']
  exact μ v t ⟨_, b .. |>.compact, hr t v, b ..|>.continuous_price⟩
  intro «X» _ L «T» hN hi m h «V» t ht
  rw [eq _ hi]
  let r : RingHom.Test i := ⟨«X»,L,«T»,hN,hi,m,h⟩
  have := hn t _ receipt r «V» rfl
  let N := n t
  unfold Real.gaussCharge at this
  rw [N.sub, N.const, N.sum .., sub_nonneg, show «u» t = t from if_pos ht] at this
  refine le_trans (le_of_eq <| rfl.sum_congr Local v J) this
  erw [hm t v _ <| b t v |>.continuous_loss r, N.mul]
  rfl
