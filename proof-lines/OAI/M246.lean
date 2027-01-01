-- Adapted from the FLTspeedrun source-token proof for Lean 4.38 and the Lines rules.
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Envelope.Close
import OAI.M93
-- From OAI/NumberTheory/Beal/Gauss/Limit.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
-- From OAI/NumberTheory/Beal/Gauss/Descent.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
/-!## Descent for product formula

Test at a prescribed finite set of places of the base field, although
coefficients needn't belong to it. Weight-descent code adapted from
`OAI.NumberTheory.ExtendedRiemannHypothesis/Price/Descent.lean`.
-/
-- From OAI/NumberTheory/Beal/Gauss/Box.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
-- From OAI/NumberTheory/Beal/Gauss/MeanFormula.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
-- From OAI/NumberTheory/Beal/Gauss/Existence.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
noncomputable section
attribute [local instance 1] Fintype.ofFinite
open Classical
  -- Revised for ShortFLT9, adapted from OpenAI.
open Topology
variable {A₂ B₁ : Type}
variable [Field A₂] {I} {F : TyOn I} [Field.Each F] {φ : ∀ i, A₂ → _} {W : Finset B₁ → ℝ}
    {w : ∀ i, AbsoluteValue (F i) ℝ} in
theorem _root_.Filter.Model.gaussPrice_limit [Nonempty B₁] {u : Ultrafilter I}
    (m : Filter.Model u φ) (hbdd : ∀ x, ∃ b, ∀ᶠ i in u, w i (φ i x) ≤ b)
    (P : ∀ i, W.Price <| w i) :
    ∃ v,
      ∃ Q : W.Price v,
        (∀ x, Filter.Tendsto (fun i => w i <| φ i x) u (𝓝 (v x))) ∧
          Q.toFlexPrice.Converges u φ (P · |>.toFlexPrice) := by
  have ha x : ∃ a, Filter.Tendsto (fun i => w i _) u _
  let ⟨b, hb⟩ := hbdd x
  let ⟨a, _, ha⟩ :=
    CompactIccSpace.isCompact_Icc.ultrafilter_le_nhds (u.map fun xc => w xc _)
      (Filter.le_principal_iff.mpr (hb.mono fun i hi => ⟨w i |>.nonneg _, hi⟩))
  use a, ha
  choose f hf using ha
  let ⟨v, hv⟩ := m.av_of_tendsto hf
  let := m.price_limit_of_tendsto (v := v) (by grind) P
  grind
open BigOperators
variable {K A₁ : Type} [Field K] [NumberField K] [Field A₂] [CharZero A₂] [Algebra.IsAlgebraic ℚ A₂]
theorem _root_.RingHom.gaussDown [Finite A₁] i T :
    ∃ (E : Type) (_ : Field E) (_ : NumberField E) (j : K →+* E) (k : E →+* A₂) (U :
      A₁ → E), i = k.comp j ∧ T = k ∘ U := by
  let := i.toAlgebra
  let E := IntermediateField.adjoin K <| Set.range T
  have : FiniteDimensional K E :=
    IntermediateField.finiteDimensional_adjoin fun y _ =>
      Algebra.IsIntegral.isIntegral (R := ℚ) y |>.tower_top
  exact
    ⟨E, inferInstance, NumberField.of_module_finite K _, Algebra.algebraMap.infer2,
      E.val.toRingHom, fun x =>
      .mk _ <| IntermediateField.subset_adjoin _ _ Set.mem_range_self.infer1, rfl, rfl⟩
def _root_.RingHom.exists_arch (i : K →+* A₂) [Fintype A₁] (T : A₁ → A₂) :
    ∃ M, i.gaussArch T M := by
  choose b hb using fun x =>
    (by   let ⟨F, _, ⟨_, _, ⟨k, ⟨U, _, h⟩⟩⟩⟩ :=
            RingHom.gaussDown (Algebra.algebraMap ℚ A₂) fun _ : Unit => T x
          apply (Set.finite_range fun σ : F →+* ℂ => σ _).subset
          rintro _ ⟨σ, rfl⟩
          use σ.comp k, congrArg.infer1 (h.congrFun ()).symm :
          (Set.range fun σ : A₂ →+* ℂ => σ <| T x).Finite) |>.image (‖·‖) |>.bddAbove
  use fun _ => ∑ x, b x, fun σ =>
    le_trans
      (Finset.sum_le_sum fun x _ => by
        apply hb
        simp)
      (Real.add_one_le_exp.infer1.trans' zero_le_one.le_add_of_nonneg_right)
variable [Field A₁] {H₁ : ExtendedRiemannHypothesis.ColdPrice A₁}
section
variable {B} [Field B] {a₁ : Gauss.Arena A₁ B} [Finite B₁]
structure _root_.ExtendedRiemannHypothesis.ColdPrice.Box
    (H : ExtendedRiemannHypothesis.ColdPrice A₁) (a : Gauss.Arena A₁ B) where
  Ω : Type
  [top : TopologicalSpace Ω]
  [compact : CompactSpace Ω]
  lab : Ω → Cone.PriceAt B
  good s : a.Good (lab s)
  upper s {X} [Finite X] L {T : X → A₁} :
    (∀ x, IsIntegral ℤ <| T x) → (lab s).price.real L (a.emb ∘ T) ≤ H.real L T
  continuous_av x : Continuous fun s => lab s |>.av x
  continuous_price {X : Type} [Finite X] L (T : X → B) :
    Continuous fun s => lab s |>.price.real L T
attribute [instance] ExtendedRiemannHypothesis.ColdPrice.Box.top
  ExtendedRiemannHypothesis.ColdPrice.Box.compact
def _root_.ExtendedRiemannHypothesis.ColdPrice.Box.Covers
    (b : ExtendedRiemannHypothesis.ColdPrice.Box H₁ a₁) i (v : FinPlace K) t :=
  ∀ p : H₁.Sample i t v,
    ∃ s,
      (∀ x, (b.lab s).av (a₁.emb x) = p.av x) ∧
        ∀ {X} [Finite X] L (T : X → A₁),
          (b.lab s).price.real L (a₁.emb ∘ T) = p.price.real L T
structure _root_.ExtendedRiemannHypothesis.ColdPrice.Valid
    (H : ExtendedRiemannHypothesis.ColdPrice A₁) (a₁ : Gauss.Arena A₁ B) (g : FnR B) p where
  good : a₁.Good p
  bdd y : p.av y ≤ g y
  upper {X : Type} [Finite X] L {T : X → A₁} :
    (∀ x, IsIntegral ℤ <| T x) → p.price.real L (a₁.emb ∘ T) ≤ H.real L T
abbrev _root_.Gauss.Code (B : Type) :=
  FnR B × ((n : ℕ) → Layout Plane n.Fin → FnR (n.Fin → B))
def _root_.Cone.PriceAt.gaussCode : Cone.PriceAt B → Gauss.Code B := fun p =>
  (p.av, fun _ => p.price.real)
def _root_.Layout.rd (L : Layout ..) T (c : Gauss.Code B) :=
  c.2.infer1 (L.comap (Finite.equivFin B₁).symm) <| T ∘ (Finite.equivFin B₁).symm
theorem _root_.Gauss.rd_code L (T : B₁ → B) p :
    Layout.rd L T (Cone.PriceAt.gaussCode p) = p.price.real L T :=
  congrArg (·.unbotD 0) (p.price.val_comap ..)
end
variable [Field B₁] {a₁ : Gauss.Arena A₁ B₁} (i₁ : K →+* A₁)
structure _root_.RingHom.Test i where
  X : Type
  [fin : Fintype X]
  L : Layout Plane X
  T : X → A₁
  ne : T ≠ 0
  int : ∀ x, IsIntegral ℤ <| T x
  M : (K →+* ℂ) → ℝ
  arch : RingHom.gaussArch i T M
attribute [instance] RingHom.Test.fin
def _root_.RingHom.unitTest : i₁.Test := ⟨Unit, Layout.atom 0 _, Function.const _ 1, one_ne_zero,
  Function.const.infer1 isIntegral_one, Function.const _ 0, fun _ => by simp⟩
variable (b : H₁.Box a₁) (r : i₁.Test) {i₁}
def _root_.RingHom.Test.prod (q : i₁.Test) : i₁.Test :=
  .mk _ (r.L.prod q.L) _ (r.ne.tmul_ne_zero q.ne) (fun _ => (r.int.infer1).mul q.int.infer1)
    (r.M + q.M) fun _ => by
      simp [Fintype.sum_prod_type, Finset.mul_sum.infer3.symm, Finset.sum_mul.infer3.symm,
        Real.exp_add]
      gcongr
      exact r.arch.infer1
      exact q.arch.infer1
def _root_.ExtendedRiemannHypothesis.ColdPrice.Box.loss s :=
  H₁.real r.L r.T - (b.lab s).price.real r.L (a₁.emb ∘ r.T)
theorem _root_.ExtendedRiemannHypothesis.ColdPrice.Box.nonneg s : 0 ≤ b.loss r s :=
  sub_nonneg.mpr <| b.upper s r.L r.int
theorem _root_.ExtendedRiemannHypothesis.ColdPrice.Box.continuous_loss : Continuous <| b.loss r :=
  continuous_const.sub (b.continuous_price ..)
theorem _root_.ExtendedRiemannHypothesis.ColdPrice.Box.loss_prod q s :
    b.loss (r.prod q) s = b.loss r s + b.loss q s := by
  simp [ExtendedRiemannHypothesis.ColdPrice.Box.loss, RingHom.Test.prod]
  rw [show a₁.emb ∘ r.T.tensorTmul q.T = Function.tensorTmul (a₁.emb ∘ r.T) (a₁.emb ∘ q.T) from
      funext fun _ => map_mul.infer3,
    H₁.real_tmul _ _ r.ne q.ne,
    (b.lab s).price.real_tmul _ _ (by simpa [funext_iff] using r.ne) <| by
      simpa [funext_iff] using q.ne]
  ring
def _root_.ExtendedRiemannHypothesis.ColdPrice.Box.Base (i : K →+* A₁) (v : FinPlace K)
    (t : ℝ) :=
  ∀ s x, (b.lab s).av (a₁.emb (i x)) = v.abv x ^ t
def _root_.Real.gaussCharge t (b : FinPlace K → H₁.Box a₁) (r : i₁.Test) V (s : ∀ v, _) :=
  t * 𝔼 σ, r.M σ - ∑ v ∈ V, v.place.weight * (b v).loss r (s v)
variable {ν : Type} {A} [Field A] {I : Type} {X} (H₁ a₁)
structure _root_.AbsoluteValue.Orthogonal (v : AbsoluteValue A ℝ) u (x : I → ν → A)
    (w : FnR ν) where
  variable_lim j : Filter.Tendsto (v <| x · j) u (𝓝 (Real.exp (w j)))
  mon_lim d : u.Tendsto (fun ξ₁ => v (d.gaussMon (x ξ₁))) (𝓝 (Real.exp (Finsupp.gaussWt d w)))
  dom (D : Finset _) (a : D → A) (d : D) c :
    c < Real.exp (Finsupp.gaussWt d w) * v (a d) →
      ∀ᶠ i in u, c < v (∑ t, Finsupp.gaussMon t.val (x i) * a t)
section
abbrev _root_.Gauss.Vars :=
  ℝ × ℕ
def _root_.Gauss.radius : FnR Gauss.Vars := fun j => -j.1
variable [Algebra (MvPolynomial Gauss.Vars A₁) B₁] [Finite X]
def _root_.Gauss.arena : Gauss.Arena A₁ B₁ :=
  .mk ((Algebra.algebraMap (MvPolynomial Gauss.Vars A₁) B₁).comp MvPolynomial.C) fun s n =>
    Algebra.algebraMap (MvPolynomial Gauss.Vars A₁) B₁ (MvPolynomial.X (s, n))
def _root_.Function.gaussLabel : FnR X → X → Gauss.Vars := fun w j =>
  (w j, Gauss.Arena.num X j)
variable [IsFractionRing (MvPolynomial Gauss.Vars A₁) B₁]
theorem _root_.Gauss.extending : Gauss.Arena.Extending (Gauss.arena : Gauss.Arena A₁ B₁) := by
  let a : Gauss.Arena A₁ B₁ := Gauss.arena
  intro f
  let x (i : Gauss.Vars → A₁ˣ) j : A₁ := i j
  have lower {P : MvPolynomial Gauss.Vars A₁} :
    P ≠ 0 →
      ∃ b,
        0 < b ∧
          ∀ {v} (_h : ∀ c, v c ≤ f c) {u : Ultrafilter <| Gauss.Vars → A₁ˣ},
            AbsoluteValue.Orthogonal v u x Gauss.radius →
              ∀ᶠ i in u, b < v (MvPolynomial.eval (x i) P)
  intro hP
  obtain ⟨d, hd⟩ : ∃ d, P.coeff d ≠ 0
  by_contra! h
  exact hP (MvPolynomial.ext.infer2 (by assumption))
  have : 0 < (Max.max (f (P.coeff d)⁻¹)) 0 + 1 := by positivity
  refine ⟨_, mul_pos (Real.exp_pos (d.gaussWt Gauss.radius)) (inv_pos.mpr this), ?_⟩
  intro v h u hx
  filter_upwards [hx.dom P.support (P.coeff ·.val) ⟨d, MvPolynomial.mem_support_iff.mpr hd⟩ _
      (mul_lt_mul_of_pos_left ((inv_lt_comm₀ this (v.pos hd)).mpr (by grind [map_inv₀]))
        Real.exp_pos.infer1)] with
    i hi
  change _ < v ((MvPolynomial.eval₂Hom _ _) P)
  rwa [LE.le.gaussExpand fun _ => id]
  choose p q hq eq using IsFractionRing.div_surjective (MvPolynomial Gauss.Vars A₁) (K := B₁)
  choose c hc0 hc using fun y => lower (hq y).ne_zero
  let r d := Real.exp (Finsupp.gaussWt d Gauss.radius) + 1
  let g y := (∑ d : (p y).support, r d.val * f ((p y).coeff d.val)) / c y
  refine .intro g fun v P vf vd => ?_
  let f (i : Gauss.Vars → A₁ˣ) j := Real.log (v (i j))
  have hf : DenseRange f := DenseRange.piMap fun _ => vd
  let := { s : Set (FnR Gauss.Vars) // s.IsOpen ∧ s.Dense }
  let l (s : this) := Filter.comap f <| 𝓝[s.val] Gauss.radius
  have : Nonempty this := .intro ⟨Set.univ, isOpen_univ, dense_univ⟩
  have : ⨅ s, l s |>.NeBot
  refine
    Filter.iInf_neBot_of_directed'
      (fun a b =>
        ⟨⟨_, a.2.1.inter b.2.1, a.2.2.inter_of_isOpen_left b.2.2 a.2.1⟩,
          Filter.comap_mono Set.inter_subset_left.nhdsWithin_mono.infer1,
          Filter.comap_mono Set.inter_subset_right.nhdsWithin_mono.infer1⟩)
      ?_
  intro s
  apply Filter.comap_neBot_iff.mpr
  intro p hp
  obtain ⟨t, ht, hx, hs⟩ := mem_nhdsWithin.mp hp
  obtain ⟨i, hi⟩ :=
    hf.exists_mem_open (ht.inter s.2.1) <| s.2.2.inter_open_nonempty _ ht <| .intro Gauss.radius hx
  tauto
  have hu s := Filter.tendsto_iff_comap.mpr <| Trans.trans Ultrafilter.of_le.infer1 (iInf_le l s)
  let u := Ultrafilter.of <| ⨅ s, l s
  have hgen s ho hd := (hu ⟨s, ho, hd⟩).eventually eventually_mem_nhdsWithin
  have hu := (hu ⟨Set.univ, isOpen_univ, dense_univ⟩).mono_right nhdsWithin_le_nhds
  have hu {ν} (e : ν → Gauss.Vars) (he : e.Injective) :
    AbsoluteValue.Orthogonal v u (fun i => x i ∘ e) (Gauss.radius ∘ e)
  let r (x : FnR Gauss.Vars) := x ∘ e
  have : Continuous r := by fun_prop
  let x i := x i ∘ e
  have val i j : v (x ..) = Real.exp (r (f i) j) := (Real.exp_log (v.pos (i _).ne_zero)).symm
  have cw (d : ν →₀ ℕ) : Continuous d.gaussWt
  exact (by fun_prop : Continuous fun w : FnR ν => ∑ j ∈ d.support, d j * w j)
  have hlim d :=
    ((cw d).tendsto _).comp ((this.tendsto Gauss.radius).comp hu) |>.rexp.congr fun i =>
      (d.mon_radius (val i)).symm
  use fun j =>
    tendsto_pi_nhds.mp ((this.tendsto Gauss.radius).comp hu) j |>.rexp.congr fun i =>
      val.infer2 |>.symm
  intro D a d c hc
  let term i t := t.val.gaussMon (x i) * a t
  rcases lt_or_ge c 0 with hneg | hnon
  exact Filter.Eventually.of_forall fun _ => hneg.trans_le v.nonneg.infer1
  have dist t s : ∀ᶠ i in u, t ≠ s → 0 < v (term i t) → v (term i t) ≠ v (term i s)
  by_cases h : t = s
  simp_all
  let g t y := t.val.gaussWt (r y) + Real.log (v (a t))
  have cg t : Continuous <| g t := by fun_prop
  have log t i (hp : 0 < v (term i t)) : Real.log (v (term i t)) = g t (f i)
  simp [term, Finsupp.mon_radius <| val i] at hp ⊢
  rw [hp.ne'.left_ne_zero_of_mul.log_mul hp.ne'.right_ne_zero_of_mul, Real.log_exp]
  have dense : Dense {x | g t x ≠ g s x}
  let ⟨j, hj⟩ := DFunLike.ne_iff.mp (Subtype.val_injective.ne h)
  let y : FnR Gauss.Vars := (fun ξ₁ => if e j = ξ₁ then 1 else 0)
  have hy d : Finsupp.gaussWt d (y ∘ e) = d j
  simp [Finsupp.gaussWt, y, he.eq_iff]
  exact fun hd => by simp [hd]
  apply dense_iff_inter_open.mpr
  rintro _ hs ⟨x, hx⟩
  by_cases h : g t x = g s x
  have ht : {b : ℝ | x + b • y ∈ _} ∈ 𝓝 0 := (hs.preimage (by fun_prop)).mem_nhds <| by simpa
  let ⟨b, hn, hts⟩ :=
    (eventually_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)).and
        (eventually_nhdsWithin_of_eventually_nhds ht)).exists
  use x + b • y, hts
  have hh t : g t (x + b • y) = g t x + b * t.val j
  simp [g, show r (x + b • y) = r x + b • y ∘ e from rfl, hy, add_right_comm]
  simp [hh, h, (show 0 < b from hn).ne', hj]
  exact ⟨x, hx, h⟩
  filter_upwards [hgen _ ((isOpen_ne_fun (cg t)) (cg s)) dense] with i hi _ hp eq
  apply hi
  rw [← log.infer2 hp, eq, log.infer2 <| eq ▸ hp]
  let : Nonempty _ := ⟨d⟩
  filter_upwards [(by simpa [term] using ((hlim d.val).mul_const _).eventually hc.lt_mem_nhds :
      ∀ᶠ i in u, c < v (term ..)),
    Filter.eventually_all.mpr fun t => Filter.eventually_all.mpr <| dist t] with i hi hdist
  let ⟨t, ht⟩ := Finite.exists_max fun t => v <| term i t
  exact
    P.ultra.apply_sum_eq_of_lt _ v.map_neg (Finset.mem_univ t)
        (fun s _ h =>
          lt_of_le_of_ne (ht s) <| hdist t s h.symm <| Trans.trans (hnon.trans_lt hi) (ht d)) ▸
      hi.trans_le (ht d)
  have := hu id Function.injective_id
  let evl i := MvPolynomial.eval (x i)
  have inj : Function.Injective ((Filter.Germ.coeRingHom u).comp (RingHom.pi evl))
  rw [injective_iff_map_eq_zero]
  intro r eq
  by_contra ne
  let ⟨c, hc, h⟩ := lower ne
  let ⟨i, hi, hz⟩ := (h vf this |>.and <| Filter.Germ.coe_eq.mp eq).exists
  exact hc.trans hi |>.ne' <| v.eq_zero.mpr hz
  let k : B₁ →+* Filter.Germ .. := IsFractionRing.lift inj
  choose rep hr using fun b => Quotient.exists_rep _
  have inj : ∀ b, _ = k b := hr
  let φ i b := rep b i
  have ev (r : MvPolynomial Gauss.Vars A₁) :
    ∀ᶠ i in u, φ i (Algebra.algebraMap _ B₁ r) = MvPolynomial.eval (x i) r :=
    Filter.Germ.coe_eq.mp <| inj.infer1 |>.trans IsFractionRing.lift_algebraMap.infer2
  have m : Filter.Model u φ := by
    constructor <;> intros <;> refine Filter.Germ.coe_eq.mp (inj.infer1.trans ?_) <;>
        simp only [map_zero, map_one, map_add, map_mul] <;>
      try simp [← inj]
    all_goals rfl
  have hg y : ∀ᶠ i in u, v (φ i y) ≤ g y
  have he (d : p y |>.support) := (this.mon_lim d.val).eventually (ge_mem_nhds lt_add_one.infer1)
  filter_upwards [Filter.eventually_all.mpr he, hc y vf this, m.mul .., ev (p y), ev (q y)] with
    i hi hj hk hp hq₂
  rw [←
    (div_eq_iff ((map_ne_zero_iff _ (IsFractionRing.injective ..)).mpr (hq y).ne_zero)).mp (eq y),
    hp, hq₂] at hk
  refine (hc0 y |>.le_div_iff₀.mpr ((hj.le.mul_le_mul_of_nonneg_left v.nonneg.infer1).trans ?_))
  rw [map_mul.infer3.symm, hk.symm]
  change v ((MvPolynomial.eval₂Hom _ _) _) ≤ _
  rw [LE.le.gaussExpand fun _ => id]
  refine Trans.trans (v.sum_le ..) (Finset.sum_le_sum fun d _ => ?_)
  simp
  exact mul_le_mul (hi d) (vf _) (v.nonneg _) <| by positivity
  let ⟨z, Q, hz, hQ⟩ := m.gaussPrice_limit (by solve_by_elim) fun _ => P
  have emb y := (ev (MvPolynomial.C y)).mono fun i hi => hi.trans MvPolynomial.eval_C.infer1
  have eq {X} [Finite X] L (T : X → A₁) : Q.real L _ = P.real L T
  apply tendsto_nhds_unique_of_eventuallyEq (hQ.real m ..) tendsto_const_nhds
  filter_upwards [Filter.eventually_all.mpr fun t => emb <| T t] with i hi
  rw [show φ i ∘ a.emb ∘ T = T from _root_.funext hi]
  have gen s n : z (a.var s n) = Real.exp (-s)
  apply tendsto_nhds_unique_of_eventuallyEq (hz _) (this.variable_lim (s, n))
  filter_upwards [ev _] with i hi
  exact congrArg v (hi.trans MvPolynomial.eval_X.infer1)
  have ar {ν} [Finite ν] (w : FnR ν) :
    a.eval w =
      (Algebra.algebraMap ..).comp (MvPolynomial.rename (Function.gaussLabel w)).toRingHom
  ext <;> simp [a, Gauss.arena, Gauss.Arena.x, Function.gaussLabel, Gauss.Arena.eval]
  use .mk z Q fun b hb => ⟨(a.var _) 0, by rw [gen, neg_neg, hb.exp_log]⟩, .mk ?_ gen ?_,
    fun y => le_of_tendsto (hz y) <| hg y, fun y =>
    tendsto_nhds_unique_of_eventuallyEq (hz _) tendsto_const_nhds <|
      emb y |>.mono fun i => congrArg v
  intro ν _ w x y h
  rw [ar] at h
  exact
    MvPolynomial.rename_injective.infer1
      (fun _ _ => fun h => (Gauss.Arena.num ν).injective <| (congrArg Prod.snd) h)
      ((IsFractionRing.injective _) B₁ h)
  intro ν X _ _ w L s hs hL T D hD d hd
  have h := hu w.gaussLabel fun _ _ h => (Gauss.Arena.num ν).injective <| congrArg Prod.snd h
  rw [eq]
  let x i := x i ∘ w.gaussLabel
  let b := Q.real L <| a.eval w ∘ T
  have hb : Filter.Tendsto (fun i => P.real L <| MvPolynomial.eval (x i) ∘ T) u (𝓝 b) := by
    apply hQ.real m .. |>.congr'
    filter_upwards [Filter.eventually_all.mpr fun t =>
        ev (MvPolynomial.rename w.gaussLabel (T t))] with
      i hi
    congr 1
    exact funext fun _ => by simp [x, ar, hi, MvPolynomial.eval_rename]
  let Dd : D :=
    .mk d
      (by
        let ⟨x, hx⟩ := Function.ne_iff.mp hd
        exact hD x (MvPolynomial.mem_support_iff.mpr hx))
  let r (k : D) := Real.exp (k.val.gaussWt (-w))
  let row i (k : D) := k.val.gaussMon (x i)
  let arb i := MvPolynomial.eval (x i) ∘ T
  let ⟨C, hC⟩ := Set.finite_range r |>.bddAbove
  apply le_of_forall_pos_le_add
  intro ε hε
  let S := row '' {i | (∀ k, v (row i k) ≤ C + 1) ∧ P.real L (arb i) ≤ b + ε / 2}
  have hsrow : ∀ᶠ i in u, row i ∈ S
  apply Filter.Eventually.mono _ fun i => Set.mem_image_of_mem row
  refine
    Filter.Eventually.and (Filter.eventually_all.mpr fun k => ?_)
      (hb.eventually (ge_mem_nhds (hε.half_pos.lt_add_of_pos_right b)))
  exact (h.mon_lim k.val).eventually
    (ge_mem_nhds (lt_of_le_of_lt (hC (Set.mem_range_self k)) (lt_add_one _)))
  have h a d c hc := (hsrow.and <| h.dom D a d c hc).exists
  have : ∀ x ∈ S, ∀ d, v (x d) ≤ C + 1
  rintro _ ⟨i, ⟨h1, _⟩, rfl⟩
  assumption
  let t := Real.exp (ε / 2)
  have ht := Real.one_lt_exp_iff.mpr hε.half_pos
  have auxLemma {M : Matrix ..} (h : IsUnit M.det) d (x : D → A₁) :
    (M.updateRow d x).det = _ * M.det
  let := Matrix.vecMul x M⁻¹
  exact
    (congrArg (M.updateRow d · |>.det)
          (Eq.trans (funext fun _ => Finset.sum_apply ..)
                (by simp [this, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ h] :
                  Matrix.vecMul this M = x) :
              ∑ k, this k • M k = x).symm).trans
      (M.det_updateRow_sum ..)
  have seed (s : Finset D) : ∃ M : Matrix .., IsUnit M.det ∧ ∀ j ∈ s, M j ∈ S
  induction s using Finset.induction_on
  exact ⟨1, by simp⟩
  rename_i j _ _ ih
  let ⟨M, hd, hrw⟩ := ih
  obtain ⟨d, hn⟩ : ∃ d, M⁻¹ d j ≠ 0
  by_contra! hz
  have e := congrArg (· j j) (M.mul_nonsing_inv hd)
  simp [Matrix.mul_apply, hz] at e
  let ⟨i, hx, hpos⟩ := h (M⁻¹ · j) d 0 (mul_pos Real.exp_pos.infer1 (v.pos hn))
  use M.updateRow j (row i)
  constructor
  rw [auxLemma hd]
  exact (isUnit_iff_ne_zero.mpr fun xc => hpos.ne' (v.eq_zero.mpr xc)) |>.mul hd
  exact fun k hk => by by_cases e : k = j <;> simp_all
  let R := (fun M : Matrix .. => v M.det) '' {M | ∀ j, M j ∈ S}
  have bdR : R.BddAbove := ⟨_, by
    rintro _ ⟨M, hM, rfl⟩
    exact Matrix.det_le fun i j => this _ (hM i) j⟩
  let ⟨N, hn, hN⟩ := seed Finset.univ
  have ha : v N.det ∈ R := ⟨N, (fun j => hN j Finset.mem_univ.infer1), rfl⟩
  have := (v.pos hn.ne_zero).trans_le <| le_csSup bdR ha
  let ⟨_, (⟨M, hM, rfl⟩), hm⟩ := exists_lt_of_lt_csSup ⟨_, ha⟩ <| div_lt_self this ht
  have ht0 := zero_lt_one.trans ht
  have hdet := isUnit_iff_ne_zero.mpr fun e => ((this.div_pos ht0).trans hm).ne' (v.eq_zero.mpr e)
  have hinv j : r Dd * v (M⁻¹ Dd j) ≤ t
  by_contra! ht'
  let ⟨ix, hx, hpos⟩ := h (M⁻¹ · j) Dd t ht'
  have : v (M.updateRow j (row ix)).det ≤ SupSet.sSup R :=
      le_csSup bdR ⟨_, fun k => by by_cases e : k = j <;> simp_all, rfl⟩
  rw [auxLemma hdet, map_mul] at this
  exact
    (ht0.div_lt_iff₀'.mp hm).not_ge <|
      Trans.trans (hpos.le.mul_le_mul_of_nonneg_right (v.nonneg _)) this
  choose i hi hr using hM
  have : (P.real L .. ≤ ε / 2 - d.gaussWt (-w) + (b + ε / 2) + s.flatWidth * Real.log ..)
  rw [WithBot.coe_le_coe.symm, ← P.val_eq_real _ hd,
    (funext fun z => by
      rw [Finset.sum_apply]
      change (T z).coeff d = (Matrix.mulVec M⁻¹ fun j => arb (i j) z) Dd
      rw [(funext fun j => (hr j ▸ LE.le.gaussExpand (hD z) .. : arb (i j) z = dotProduct (M j)
          (fun k => (T z).coeff k.val)) :
          (fun j => arb (i j) z) = Matrix.mulVec M fun k => T z |>.coeff k.val),
        Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul.infer1 hdet, Matrix.one_mulVec] :
      Finsupp.gaussCoeff T d = ∑ j, M⁻¹ Dd j • arb (i j)),
    WithBot.coe_add]
  apply P.val_sum_le hs hL
  intro j
  rw [P.val_smul, WithBot.coe_add]
  apply add_le_add _ <| Trans.trans (P.val_le_real ..) (WithBot.coe_le_coe.mpr (hi j).2)
  rw [ExtendedRiemannHypothesis.logBot_exp.infer1.symm, Real.exp_sub]
  exact LE.le.logBot_mono (v.nonneg _) ((le_div_iff₀' Real.exp_pos.infer1).mpr (hinv j))
  simp [b] at this
  linarith
end
variable {ν₁} {S : i₁.System} [Fintype X] [Nonempty X] {T : Gauss.Trial A₁ ν₁ X}
theorem _root_.RingHom.System.Core.empirical_pf [Cone.Costs] (hs : S.Core) [Finite ν₁] {J}
    [Fintype J] [Nonempty J] {sign : J → FnB ν₁} {d M} (h : T.Arch i₁ d.radius M sign) :
        S.PolynomialFormula d (M · + T.dim) (T.price S.arena) (S.coldPrice T d.w) := by
  apply Gauss.pf_eps.infer1
  intro σ
  simpa using
    (((tendsto_nhdsWithin_of_tendsto_nhds (@Filter.tendsto_id ℝ (𝓝 0))).const_add 1).mul_const
          _).add_const
      T.dim
  intro ε hε
  let ⟨R, hR⟩ := T.env.rows_exists
  have ht p w :
    Filter.atTop.Tendsto (T.stage S.arena R · p w) (𝓝 (T.price S.arena p w))
  rw [Gauss.Trial.price]
  exact hR ▸ R.costsTendsto_cost T.body_sep.infer3
  let f := T.stage S.arena R
  suffices he :
    ∀ᶠ j in Filter.atTop,
      S.PolynomialFormula d (fun x => (1 + ε) * M x + T.dim) (f j) <| f j S.cold d.w - ε
    by
    have := (ht S.cold d.w).sub_const ε
    simp only [RingHom.System.PolynomialFormula, Mean.sub, Mean.const] at he ⊢
    apply le_of_tendsto_of_tendsto _ _ he
    swap
    exact
      (tendsto_finsetSum _ fun σ _ =>
            (tendsto_const_nhds.add (ht.infer2.sub this)).add <|
              ht.infer2 |>.sub this |>.const_mul _).const_smul
        _
    refine tendsto_finsetSum.infer1 fun v _ => (this.sub ?_).const_mul.infer1
    obtain ⟨_, _, hr, this⟩ := hs.regular ..
    apply ((hr _ _) _ _) (hs.bounded_price ..) fun _ => ht ..
    intro
    simp [Gauss.Trial.stage, T.tape_ord]
    exact this.infer2 |>.sub continuous_const
    exact fun _ _ h _ => R.stage_antitone T.body_sep.infer3 h
  filter_upwards [Cone.Costs.concentration R (T.body_sep S.arena ..) ε hε] with r hr
  obtain ⟨n, s, hn, hne, hcold, htyp⟩ := hr
  let := Fintype.ofFinite (T.batchTape R r s).idx
  let ⟨k, hk⟩ := T.gears_unit
  have : (T.batchTape R r s).total ≠ 0
  let ⟨w, hw⟩ := hne
  unfold Gauss.Trial.batchTape Gauss.Trial.tape
  refine Function.ne_iff.mpr ⟨fun i₁ => ((T.listen ..).encode (w i₁), k), ?_⟩
  rw [w.total_batch_encode.infer1 T.listen_sep.infer2 hw _, Finset.prod_eq_one fun _ _ => hk.infer1]
  simp
  apply
    hs.polynomialFormulaTransfer (Nat.cast_pos.mpr hn)
      (hs.pf_sign (sign := sign) (T.batchTape ..).lay this
          (fun i₁ => by
            rw [Cone.Fam.total_apply]
            exact
              Gauss.intPoly.infer2 |>.sum_mem fun v _ =>
                Subring.prod_mem _ (t := Finset.univ) fun j _ =>
                  T.tape_coeff_int _ _ (v.val j) (i₁ j)) <|
        fun σ z hz => by
          let ⟨b, hb, hm⟩ := h σ z hz
          refine
            le_trans (b := ∏ j, Real.exp (n * T.dim + n * (1 + ε) * 𝔼 x, b j x))
              (Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg.infer1)
                fun j _ => ?_)
              ?_
          have hb x k :
            ‖σ.eval₂Hom (Function.gaussSigned (sign j) z) (T.gears.coeff x k)‖ ≤
              Real.exp (b j x) := by
            simp
            simpa [Function.gaussSigned] using! hb j x k
          let (i₁ : _) := Fintype.ofFinite <| T.idx i₁
          have hb0 x := by
            have := hb x k
            rwa [hk, map_one, NormOneClass.norm_one, Real.one_le_exp_iff] at this
          let enc (p : s × (n.Fin → ∀ j, T.idx j)) : T.batchTape R r s |>.idx := fun j =>
            (T.listen.infer2.encode (p.1.val j), p.2 j)
          let := Finset.univ.image enc
          rw [RingHom.anorm, ←
            this.subset_univ.sum_subset <| fun a _ ha => by
              suffices (T.batchTape ..).total a = 0 by simp [this]
              rw [Cone.Fam.total_apply]
              refine Finset.sum_eq_zero fun v _ => ?_
              simp [Gauss.Trial.batchTape, Gauss.Trial.tape, Fintype.prod_ite_zero]
              refine fun he => False.elim ?_
              exact
                ha
                  (Finset.mem_image.mpr
                    ⟨(v, _), Finset.mem_univ.infer1, funext fun j => Prod.ext (he j) rfl⟩),
            Real.exp_add]
          apply
            le_trans _
              (mul_le_mul_of_nonneg_right
                (show this.card ≤ Real.exp.infer1 from
                  le_trans (by exact_mod_cast Finset.card_image_le)
                    (by
                      simp (disch := positivity) [Gauss.Trial.dim, Real.exp_nat_mul, Real.exp_add,
                        Real.exp_sum, mul_pow,
                        Real.exp_log]
                      exact_mod_cast s.card_le_univ.trans_eq <| by simp :
                      Fintype.card.infer1 ≤ Real.exp.infer1))
                Real.exp_pos.infer1.le)
          rw [nsmul_eq_mul.infer2.symm]
          exact Finset.sum_le_card_nsmul _ _ _ fun a ha => by
            obtain ⟨⟨⟨w, hw⟩, q⟩, _, rfl⟩ := Finset.mem_image.mp ha
            erw [w.total_batch_encode T.gears (T.listen_sep R r) hw q, map_prod, norm_prod]
            apply
              ((Finset.prod_le_prod₀ fun _ _ => norm_nonneg.infer1) <| fun j _ =>
                  hb.infer2).trans
            rw [Real.exp_sum.infer2.symm, Real.exp_le_exp, Finset.expect_eq_sum_div_card,
              Finset.card_univ, Nat.card_eq_fintype_card.symm]
            exact htyp w hw (b j) hb0
          rw [Real.exp_sum.infer2.symm, Finset.sum_add_distrib, Finset.sum_const,
            Finset.mul_sum.infer3.symm, Finset.card_mul_expect.infer2.symm, Finset.card_univ]
          grw [hm]
          apply le_of_eq
          ring)
      hs.bounded_poly.infer1
      (fun v t w => by
        simp [Gauss.Trial.stage, T.tape_ord]
        exact (hs.bdd_real ..).sub Real.bddConst.infer1 :
        S.gaussBounded (T.stage S.arena R r))
  intro p _ w
  have ord p w :
    (T.body S.arena p w |>.backed R r |>.batch s).ord =
      S.polyProf (T.batchTape ..).lay (T.batchTape R r s).total p w
  erw [Cone.Costs.ord_eq
      (Cone.PriceModel.Body.gen_sum fun i₁ =>
        T.tape_gen R r S.arena p w |>.comap fun x : s => x.val i₁)]
  exact
    congrArg.infer1 <|
      funext fun _ => by
        simp [Gauss.Trial.batchTape, Gauss.Trial.tape, Cone.Fam.total_apply, apply_ite]
  simp only [← ord, f, Gauss.Trial.stage]
  exact Trans.trans (sub_le_sub ((Cone.Costs.ord_batch_le _ _) _ hne) hcold) (le_of_eq <| by ring)
variable [CharZero A₁] [Algebra.IsAlgebraic ℚ A₁] [Cone.Costs] in
theorem _root_.RingHom.System.Core.gaussValid (hs : S.Core) : S.Valid
    where
  hom := by
    intro ν X _ _ _ T w g hg
    unfold RingHom.System.coldPrice
    rw [le_antisymm
          ((by  intro _ _ L T hi
                exact hs.hom L hi hg |>.ge : Gauss.Arena.Dominates ..).price_le T
            (hs.cold_good.scale hg) hs.cold_good w) <|
        (by   intro _ _ L T hi
              exact hs.hom L hi hg |>.le : Gauss.Arena.Dominates ..).price_le T hs.cold_good
          (hs.cold_good.scale hg) w,
      Gauss.Trial.price_scale, hg.ne'.mul_inv_cancel_left₀]
  nonneg T w _ _ _ s := sub_nonneg.mpr (hs.price_le ..)
  bdd T w v _ _ := Real.bddConst.infer1.sub (hs.bounded_price ..)
  bound := by
    intro ν X _ _ _ T v
    obtain ⟨c, hc⟩ :
      ∃ c, T.Arch i₁ (fun _ _ => 0) (fun _ => c) fun _ : Unit => fun _ => Bool.false
    let p (t : X × T.gears.idx) := T.gears.coeff t.1 t.2
    choose M hM using fun t =>
      RingHom.exists_arch (Algebra.algebraMap ℚ A₁) <| fun d : (p t).support => (p t).coeff d
    choose B hB using fun t => Set.finite_range (M t) |>.bddAbove
    let ⟨c, hc⟩ := Set.finite_range B |>.bddAbove
    use c, fun σ z hz => ⟨c, ?_, by simp⟩
    intros
    rw [norm_prod.infer2.symm, map_prod.infer3.symm, le_rfl.gaussExpand]
    apply norm_sum_le.infer2.trans
    apply
      le_trans _
        (Trans.trans (by solve_by_elim)
          (Real.exp_le_exp.mpr (Trans.trans (hB _ ⟨_, rfl⟩) (hc ⟨_, rfl⟩))))
    simp [Finsupp.gaussMon, hz, p]
    refine ⟨(c + T.dim) / v.place.weight, fun w t ht => ?_⟩
    let d : Gauss.Params .. := .mk { v } t ht w w w 0 le_rfl
    rw [←
      (by
        funext
        simp [Gauss.Params.radius, d] : d.radius = fun _ _ => 0)] at hc
    rw [mul_div_assoc.infer3.symm, v.place.weight_pos.le_div_iff₀']
    unfold RingHom.System.loss
    simpa [RingHom.System.PolynomialFormula, d, RingHom.System.coldPrice] using hs.empirical_pf hc
  pf := by
    intro ν X _ _ _ T w V t ht M w₁ w₂ q hq J _ _ sign h
    exact hs.empirical_pf (d := .mk V _ ht w w₁ w₂ q hq) h
theorem _root_.NoCrossing.existence (hc : NoCrossing) [Cone.Costs] : Gauss.Existence := by
  intro K A _ _ _ _ _ _ i
  let ⟨H, pf⟩ :=
    (Function.Price.Tower.grows_project.pf fun _ =>
        ExtendedRiemannHypothesis.Envelope.localProductFormula_of_height
          (Function.Price.Height.exists_of_heightObstruction
            ((@fun cube K _ _ => by
                let ⟨H, metric, hom, square⟩ := cube K
                use H, metric, hom
                intro _
                have h {S} [FiniteNE S] s :
                  TensorPrice.Price.FiniteObstruction K S <| H.pull s := by
                  apply TensorHeight.fence_of_no_discount
                  intro sale
                  obtain ⟨w, supply⟩ := square s sale.tile sale.tests
                  let ⟨a, b, unit⟩ := w.unit
                  let p := H.pull w.b
                  have one : p.d a b = 1 := by rw [H.d_pull, metric, unit]
                  let H₀ := H.pull s
                  let γ := w.β + H₀ sale.tile
                  have hg : 0 ≤ γ := w.nonneg.add_nonneg H₀.nonneg.infer1
                  obtain ⟨D, C, Y, gap, off⟩ :
                    ∃ D C Y : TensorPrice.Menu ..,
                      p.pay Y < p.pay D ∧ ∀ q, w.U.BoundaryBound γ w.C D C Y q
                  have := Trans.trans (lt_of_lt_of_eq zero_lt_one one.symm) (p.d_width id ..)
                  obtain ⟨d, c, y, gap, hd, hy⟩ :
                    ∃ d c y : TensorPrice.Menu ..,
                      p.pay y < p.pay d ∧
                        p.pay d < p.pay c + (γ - 1) ∧ p.pay c + (γ - 10) < p.pay y
                  let A :=
                    Not.menuSingle (TensorPrice.Raw.edge K a b (Fin 2)).obj
                      (TensorPrice.Raw.edge_ne _ _ _ _)
                  have : p.pay A = 1 := Trans.trans p.pay_single.infer1 one
                  use A ^ (⌊γ⌋₊ + 1), A ^ 4, A ^ ⌊γ⌋₊
                  simp [this]
                  constructor <;> linarith [hg.floor_le, Nat.lt_floor_add_one γ]
                  let ⟨N, sub, opn, pin⟩ :=
                    mem_nhds_iff.mp
                      (Filter.inter_mem w.nhds
                        (Filter.inter_mem
                            ((isOpen_lt d.pay_continuous
                                  (c.pay_continuous.add continuous_const)).mem_nhds
                              hd)
                          ((isOpen_lt (c.pay_continuous.add continuous_const)
                                y.pay_continuous).mem_nhds
                            hy)))
                  obtain ⟨x, z, eq, mono, big⟩ :=
                    p.tensorHeightPenalty TensorHeight.ruler
                      (by
                        rw [TensorHeight.ruler, TensorPrice.Price.pay_single]
                        assumption)
                      ((TensorPrice.Price.compact.infer1.of_isClosed_subset
                            (isClosed_eq TensorPrice.Obj.continuous_eval.infer1 continuous_const)
                            fun p hp a b =>
                              Trans.trans (TensorPrice.Price.d_width ..) hp.le_of_eq).diff
                        opn)
                      (@fun _ h => by
                        simp [TensorHeight.ruler]
                        exact h.1)
                      (fun h => h.2 pin)
                      ((d.pay_continuous.sub c.pay_continuous).max
                        ((c.pay_continuous.add
                              ((continuous_const (y := (w.C : ℝ))).mul
                                (TensorPrice.Obj.continuous_eval
                                  (id.rawLabel K (Fin 2)).obj))).sub
                          y.pay_continuous))
                  refine
                    ⟨d * x * x, c * x * z, y * z * z, ?_, this.boundaryBoundAll fun q norm => ?_⟩
                  simp_all
                  by_cases h : q ∈ N
                  let ⟨mem, low, high⟩ := sub h
                  change q.pay d < q.pay c + (γ - 1) at low
                  change q.pay c + (γ - 10) < q.pay y at high
                  left
                  refine
                    .intro 1 <| .intro zero_lt_one
                      ⟨by
                          rwa [(by
                              ext
                              simp : q.scale .. = q)],
                        ?_, ?_⟩
                  simp
                  linarith only [mono q, low]
                  simp
                  linarith only [mono q, high]
                  have := max_le_iff.mp (by solve_by_elim)
                  right
                  simp [TensorPrice.Price.width] at this ⊢
                  grind
                  refine
                    gap.not_ge <| TensorPrice.Price.pay_tx.infer1 <| TensorPrice.Menu.Finance.tx ?_
                  refine @fun B _ _ f =>
                    TensorPrice.Menu.Finance.credit (f.menuMap C) fun a => ?_
                  let ⟨n, hn⟩ := exists_nat_gt (w.C - a)
                  obtain ⟨d, nd, h⟩ := supply n
                  let F := Sum.map f (id : d.X → d.X)
                  have upper p :
                    ∃ q' : TensorPrice.Price K <| B ⊕ d.X,
                      ∃ scale,
                        ∃ err : FnR d.Tile,
                          q'.pull Sum.inl = p ∧
                            0 ≤ scale ∧
                              let q := q'.pull F
                              (∀ i, ∀ x ∈ sale.tests, q (d.place i x) ≤ scale * H₀ x + err i) ∧
                                q d.scaffold.obj +
                                    ∑ i, (scale * (H₀ sale.tile - 20) + 2 * err i) ≤
                                  d.J * ((p.pull f).pay Y - (p.pull f).pay C) := by
                    rcases off (p.pull f) with ⟨t, ht, mem, _, yield⟩ | ⟨_, yield⟩
                    obtain ⟨q', ext, sp, e, _, he, low⟩ := h.upper f (p.scale t ht.le) mem
                    have hn : (0 : ℝ) < d.N := mod_cast d.Npos
                    let := t⁻¹ * (d.N : ℝ)⁻¹
                    refine
                      ⟨q'.scale t⁻¹ (by positivity), this, (this * e ·), ?_, by positivity, ?_⟩
                    change (q'.pull Sum.inl).scale _ (by positivity) = p
                    ext
                    grind [TensorPrice.Price.scale_apply]
                    constructor
                    intro i x hx
                    rw [mul_add.infer3.symm, mul_assoc]
                    apply mul_le_mul_of_nonneg_left (hn.le_inv_mul_iff₀.mpr (by solve_by_elim))
                    positivity
                    refine (ht.mul_le_mul_iff_right₀.mp ?_ : t⁻¹ * q'.pull F d.scaffold.obj + _
                        ≤ _)
                    rw [mul_add, ht.ne'.mul_inv_cancel_left₀]
                    refine (sp.add_le_add (show _ ≤ d.J * (H₀ sale.tile - 18) from ?_)).trans ?_
                    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, d.card,
                      nsmul_eq_mul, Nat.cast_mul, Finset.mul_sum.infer3.symm,
                      Finset.mul_sum.infer3.symm]
                    grw [he]
                    exact le_of_eq (by grind)
                    nlinarith
                    let ⟨q', ext, sp, low⟩ := h.rough f p
                    refine ⟨q', 0, fun _ => 0, ext, le_rfl, ⟨by grind, ?_⟩⟩
                    simp only [MulZeroClass.zero_mul, MulZeroClass.mul_zero, add_zero,
                      Finset.sum_const_zero]
                    rw [TensorPrice.Price.width_pull, Function.comp_id] at yield
                    nlinarith
                  choose q scale err ext nn track hi using upper
                  let : TensorHeight.WeightedPrices .. :=
                    .mk q _ fun p => mul_nonneg (nn p) sale.nonneg
                  have nz i : d.place i sale.tile ≠ 0 := by simp
                      [Schanuel.Cube.Device.place, sale.live]
                  have live : d.tensorHeightGrid sale.tile ≠ 0 :=
                    d.live.mul_ne_zero (Finset.prod_ne_zero_iff.mpr (by solve_by_elim))
                  refine
                    .intro d.J <| .intro d.Jpos
                      <| .intro _ <| .intro inferInstance
                        <| .intro Sum.inl <| .intro Sum.inl_injective
                          <| .intro this <| .intro ext
                            ⟨Not.menuSingle _ (by simpa using live : Function.objMap F _ ≠ 0),
                              ?_, fun q' => ?_⟩
                  rintro _ rfl
                  have tiles i : this.PowerBound (F.objMap (d.place i sale.tile)) ..
                  rw [Schanuel.Cube.Device.place, Function.objMap_map]
                  apply sale.bond _ this scale (fun p => err p i) nn fun _ => rfl
                  intro p x hx
                  rw [Function.objMap_map.infer3.symm]
                  exact track p i x hx
                  rw [Schanuel.Cube.Device.tensorHeightGrid, map_mul, map_prod]
                  have aux (t : Finset d.Tile) :
                    this.PowerBound (∏ i ∈ t, F.objMap (d.place i sale.tile)) (∑ i ∈ t, -1) <|
                      fun p => ∑ i ∈ t, (scale p * (H₀ sale.tile - 20) + 2 * err p i)
                  induction t using Finset.induction_on
                  exact TensorHeight.WeightedPrices.PowerBound.one
                  rename_i j _ hj ih
                  simp only [hj.prod_insert, hj.sum_insert]
                  exact (tiles j).mul ih

                  have : this.PowerBound (d.scaffold.map F).obj (w.C * d.J : ℕ) ..
                  have ind := d.indicator
                  have sp := h.sparse
                  have : d.scaffold.val.IntegralEntries :=
                    fun _ => by grind [isIntegral_zero, isIntegral_one]
                  apply this.of_fits
                  rintro (w | σ)
                  exact fun x =>
                    Trans.trans (w.val.abv_le_one ⟨_, this x⟩)
                      (Real.one_le_rpow (by norm_num) Nat.cast_nonneg.infer1)
                  rw [TensorHeight.LocalIndex.LocalBound.arch_iff]
                  rw [Set.ncard_eq_toFinset_card] at sp
                  have e x :
                    ‖σ.embedding (d.scaffold.val x)‖ = if (d.scaffold.val x ≠ 0) then 1 else 0
                  rcases ind x with h | h <;> simp [h]
                  simp_rw [e]
                  rw [Finset.sum_boole]
                  norm_cast
                  simpa [Function.support] using sp
                  refine (this.mul (aux Finset.univ)).mono ?_ fun p => ?_
                  simp only [Finset.sum_const, Finset.card_univ, d.card, nsmul_eq_mul,
                    Nat.cast_mul]
                  linarith [mul_le_mul_of_nonneg_left
                      (sub_le_comm.mp (hn.le.trans (Nat.cast_le.mpr nd))) d.J.cast_nonneg]
                  simp only [TensorPrice.Price.pay_pull.infer3.symm]
                  exact hi p
                  simp only [TensorPrice.Price.pay_pull.infer3.symm]
                  let q := q'.pull F
                  rw [TensorPrice.Price.pay_single,
                    show (q'.pull Sum.inl).pull f = q.pull Sum.inl
                      by
                      rw [TensorPrice.Price.pull_comp.infer3.symm,
                        TensorPrice.Price.pull_comp.infer3.symm]
                      rfl]
                  change _ ≤ q (d.tensorHeightGrid sale.tile)
                  rcases off (q.pull Sum.inl) with ⟨t, ht, mem, low, _⟩ | ⟨low, _⟩
                  have := h.lower (q.scale t ht.le) mem
                  simp only [TensorPrice.Price.scale_apply, Finset.mul_sum.infer3.symm,
                    mul_add.infer3.symm] at this
                  unfold Schanuel.Cube.Device.tensorHeightGrid
                  rw [q.mul d.live live.right_ne_zero_of_mul, q.prod _ _ fun i _ => nz i]
                  nlinarith
                  exact
                    Trans.trans
                      (mul_nonpos_of_nonneg_of_nonpos Nat.cast_nonneg.infer1 (sub_nonpos.mpr low))
                      q.nonneg.infer1
                intro X tX L v hn hv a ha δ hd fail
                let S := Insert.insert 0 L.supp
                let f : S → Plane := Subtype.val
                have : Finite S := L.finite_supp.insert.infer1
                let ⟨g, hg⟩ := Subtype.val_injective (p := (· ∈ S)).hasLeftInverse
                have eg x hx := congrArg f <| hg ⟨x, Set.mem_insert_of_mem _ hx⟩
                let M := L.map g
                have : M.map f = L
                rw [Layout.map_comp.infer3.symm]
                exact Trans.trans (L.map_congr (eg ·)) L.map_id
                apply h f M v hn hv a ha δ hd
                apply fail.mono
                intro n h t
                let ⟨w, hw, g⟩ := h t
                use w, hw
                rw [(this.symm ▸ rfl : H.pull f _ = H (Layout.rawOf L v).obj)]
                intro nz
                rw [← (by simp [this] : (M.pow n).map f = L.pow n)] at g
                exact g (by simpa : Function.objMap f _ ≠ 0) :
                Schanuel.Cube.Amplification → TensorHeight.HeightObstruction)
              fun K _ _ => by
                obtain ⟨H, h, m⟩ :=
                  Schanuel.Cube.minimal
                      (Schanuel.Cube.Geodesic.proper.isCompact_preimage isCompact_singleton) <|
                    @TensorPrice.plane hc K _ _
                have h : TensorPrice.Price.Base H := .mk h m
                use H, h.dist, h.homog, Function.cubeReduction Schanuel.Cube.Challenge.wins h))
          _ :
      ∃ H : ExtendedRiemannHypothesis.ColdPrice A, H.ProductFormula)
  let B := FractionRing (MvPolynomial Gauss.Vars A)
  let a : Gauss.Arena A B := Gauss.arena
  apply Exists.imp fun _ => RingHom.System.Core.gaussValid
  have box (v : FinPlace K) d :
    ∃ b : ExtendedRiemannHypothesis.ColdPrice.Box H a, ∀ t, 0 < t → t ≤ d → b.Covers i v t
  choose z hz hi using fun x : A =>
    (IsFractionRing.isAlgebraic_iff ℤ .. |>.mpr <|
        Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x).exists_integral_multiple
  let ⟨g, hg⟩ := (Gauss.extending : a.Extending) fun x => 1 / v.abv (z x) ^ d
  let S := Cone.PriceAt.gaussCode '' {p | ExtendedRiemannHypothesis.ColdPrice.Valid H a g p}
  choose lab h he using fun c : S => c.property
  have : CompactSpace S
  constructor
  rw [isCompact_iff_ultrafilter_le_nhds]
  intro u _
  have : Filter.Model (u : Filter S) fun _ => @id B := by constructor <;> simp
  let ⟨v, Q, hv, hQ⟩ :=
    this.gaussPrice_limit (fun y => .intro _ <| Filter.Eventually.of_forall fun i => h i |>.bdd y)
      (lab · |>.price)
  have gen r n :=
    tendsto_nhds_unique_of_eventuallyEq hv.infer1 tendsto_const_nhds <|
      Filter.Eventually.of_forall fun i => h i |>.good.generic r n
  let ⟨i₀, _⟩ := u.eventually_true.exists
  use
    ⟨_,
      .mk v Q fun x hx => ⟨a.var (-x.log) 0, by rw [gen, neg_neg, hx.exp_log]⟩,
      by
      refine
        .mk (.mk (h i₀).good.inj gen ?_) (fun y => le_of_tendsto' hv.infer1 fun i => h i |>.bdd y)
            ?_
      intro ν X _ _ w L s hs hL T D hD d hd
      exact
        le_of_tendsto_of_tendsto' (hQ.real this .. |>.sub_const _)
          (hQ.real this .. |>.add_const _) fun i => h i |>.good.lower w hs hL hD hd
      intro X _ L T hT
      exact
        le_of_tendsto' (hQ.real this ..) fun i =>
          ExtendedRiemannHypothesis.ColdPrice.Valid.upper (h i) _ hT,
      rfl⟩,
    trivial
  rw [nhds_subtype, Filter.map_le_iff_le_comap.symm]
  exact
    Filter.Tendsto.congr he <|
      Filter.Tendsto.prodMk_nhds (tendsto_pi_nhds.mpr hv) <|
        tendsto_pi_nhds.mpr fun _ =>
          tendsto_pi_nhds.mpr fun _ => tendsto_pi_nhds.mpr (hQ.real this _)
  refine
    .intro (.mk S lab (h · |>.good) (fun xc => ExtendedRiemannHypothesis.ColdPrice.Valid.upper
        (h xc))
        ?_ ?_)
      ?_
  refine fun y => (?_ : Continuous fun i => (lab i).gaussCode.1 y)
  simp_rw [he]
  fun_prop
  intro X _ L T
  simp_rw [Gauss.rd_code.infer3.symm, he]
  unfold Layout.rd
  fun_prop
  intro t ht htd p
  let ⟨q, hgood, ⟨hbdd, hav, hpr⟩⟩ :=
    hg _ p.price
        (fun x => by
          have h := hi x
          have hpos := v.abv.pos <| show (z x : K) ≠ 0 by exact_mod_cast hz x
          apply (le_div_iff₀' hpos.rpow_pos_of_pos.infer1).mpr
          simp at h
          have := p.price.ultra.abv_le_one_of_isIntegral h
          rw [map_mul, ← map_intCast i, p.av_map] at this
          grw [Real.rpow_le_rpow_of_exponent_ge hpos (by simpa using v.abv_le_one (z x)) htd]
          exact this) <|
      by
      let ⟨y, hy⟩ := v.place.isNontrivial.exists_abv_gt_one
      let a := i y
      have ha : 1 < p.av a
      rw [p.av_map]; exact Real.one_lt_rpow hy ht
      let m := Homeomorph.mulRight₀ _ ha.log_pos.ne'
      apply (m.surjective.denseRange.comp Rat.denseRange_cast m.continuous).mono
      rintro _ ⟨q, rfl⟩
      let ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq a q.den_pos
      use
        Units.mk0 (z ^ q.num) <|
          zpow_ne_zero.infer1 <| by
            rintro rfl
            rw [hz.symm, q.den_ne_zero.zero_pow, map_zero] at ha
            linarith
      change Real.log (p.av <| z ^ q.num) = q * Real.log _
      rw [hz.symm, map_pow, Real.log_pow, map_zpow₀, Real.log_zpow, Rat.cast_def]
      field_simp
  have hv : ExtendedRiemannHypothesis.ColdPrice.Valid H a g q
  use hgood
  intro X _ L T hT
  rw [hpr]
  rcases eq_or_ne T 0 with rfl | hn
  simp
  rw [WithBot.coe_le_coe.symm, ← p.price.val_eq_real _ hn, ← H.val_eq_real _ hn]
  exact p.upper L fun xc => p.price.ultra.abv_le_one_of_isIntegral (hT xc)
  let s : S := ⟨_, q, .intro hv rfl⟩
  use s, fun x => Trans.trans (congrArg (·.1 <| a.emb x) (he s)) (hav x)
  intro X _ L T
  rw [Gauss.rd_code.infer3.symm, he, Gauss.rd_code, hpr]
  have wit {t} (ht : 0 < t) (b : FinPlace K → ExtendedRiemannHypothesis.ColdPrice.Box H a)
    (hb : ∀ v, b v |>.Covers i v t) (r : RingHom.Test i) V : ∃ s, 0 ≤ t.gaussCharge b r V s
  cases r
  rename_i X _ L T hn hi M h
  obtain ⟨E, _, _, j, k, U, rfl, rfl⟩ := i.gaussDown T
  have : U ≠ 0
  rintro rfl
  simp_all
  have hui x := isIntegral_algHom_iff k.toIntAlgHom k.injective (hi x)
  let ⟨P, hP⟩ := pf (k.comp j) k L this hui V ht
  let p v := if hv : v ∈ V then P ⟨v, hv⟩ else (LT.lt.sample_nonempty pf.infer2 ht v).some
  choose s _ hs using fun v => hb v (p v)
  use s
  simp only [Real.gaussCharge, ExtendedRiemannHypothesis.ColdPrice.Box.loss, hs]
  rw [sub_eq_add_neg, add_comm, Finset.sum_attach.infer2.symm, Finset.sum_neg_distrib.infer1.symm]
  refine
    hP.trans <|
      add_le_add (Finset.sum_le_sum fun v _ => ?_) <|
        mul_le_mul_of_nonneg_left
          (by
            rw [Function.priceArch, Function.Price.expect_mk.infer1.symm, j.expect_comp.infer1.symm]
            gcongr with τ
            rw [Real.log_le_iff_le_exp this.archEu_pos.infer1]
            let := k.toAlgebra
            let := τ.toAlgebra
            have : Algebra.IsAlgebraic E A := Algebra.IsAlgebraic.tower_top (K := ℚ) E
            let σ : A →ₐ[E] ℂ := IsAlgClosed.lift
            rw [← show σ.toRingHom.comp k = τ from σ.comp_algebraMap]
            apply le_trans.infer1 <| h σ.toRingHom
            simp [NumberField.InfinitePlace.archEu, finsum_eq_sum_of_fintype])
          ht.le
  rw [mul_neg.infer2.symm, neg_sub, show p v.val = P v from dite_eq_left v.property]
  let u (t : ℝ) := if 0 < t then t else 1
  have hu t : 0 < u t := by grind
  have sl t v :
    ∃ b : ExtendedRiemannHypothesis.ColdPrice.Box H a, b.Covers i v (u t) ∧ b.Base i v (u t)
  let ⟨b, hb₀⟩ := box v (u t)
  let S := {s | ∀ x, (b.lab s).av (a.emb (i x)) = v.abv x ^ u t}
  have : CompactSpace S
  refine isCompact_iff_compactSpace.mp <| IsClosed.isCompact ?_
  unfold S
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_eq b.continuous_av.infer1 continuous_const
  refine
    ⟨.mk S _ (fun s => b.good.infer1) (fun s => b.upper.infer1) (fun _ =>
        b.continuous_av.infer1 |>.comp continuous_subtype_val) fun _ _ =>
        b.continuous_price.infer2 |>.comp continuous_subtype_val,
      ?_, fun s => s.property⟩
  intro p
  obtain ⟨s, ha, hq⟩ := hb₀ _ (hu t) le_rfl p
  use ⟨s, fun x => Trans.trans ha.infer1 (p.av_map x)⟩
  choose b hb base using sl
  choose n hn using fun t =>
    Set.meanSolve
        {f | ∃ (r : RingHom.Test i) (V : Finset.infer1), f = Real.gaussCharge (u t) (b t) r V}
        ⟨RingHom.unitTest i, ∅, funext fun s => by simp [Real.gaussCharge, RingHom.unitTest]⟩
        (by
          rintro _ ⟨r, V, rfl⟩ _ ⟨q, W, rfl⟩
          refine ⟨_, ⟨r.prod q, V ∪ W, rfl⟩, fun s => ?_⟩
          simp only [Real.gaussCharge, ExtendedRiemannHypothesis.ColdPrice.Box.loss_prod]
          simp only [RingHom.Test.prod, Finset.expect_add_distrib, mul_add,
            Finset.sum_add_distrib, Pi.add_apply, ← add_sub_add_comm]
          rw [sub_le_sub_iff_left]
          apply add_le_add <;> apply Finset.sum_le_sum_of_subset_of_nonneg <;>
            first
            | exact fun v _ _ => mul_nonneg v.place.weight_pos.le <| b t v |>.nonneg ..
            | simp)
        (by
          rintro _ ⟨r, V, rfl⟩ ε hε
          exact wit (hu t) (b t) (hb t) .. |>.imp fun _ h => add_nonneg h hε.le) <|
      by
      rintro _ ⟨r, V, rfl⟩
      apply Continuous.bdd_of_continuous
      have h v := (b t v).continuous_loss r
      unfold Real.gaussCharge
      fun_prop
  choose M hr hm using fun t v => ((n t).map fun s => s v).exists_regular
  obtain ⟨_ | v, this⟩ := Place.base_surjective (K := K) <| Option.some <| .mk 2 Nat.prime_two
  cases this
  choose c hc using fun v => box ..
  let C₀ := c v
  let S (r : RingHom.Test i) := {s | C₀.loss r s ≤ 0}
  have ne r : S r |>.Nonempty
  have := (wit zero_lt_one c (fun y => hc y _ zero_lt_one le_rfl) r { v }).nonempty.map (· v)
  obtain ⟨s, -, hs⟩ :=
    isCompact_univ.exists_isMinOn Set.univ_nonempty (C₀.continuous_loss r).continuousOn
  use s, nonpos_of_mul_nonpos_right ?_ v.place.weight_pos
  apply
    ge_of_tendsto <| by
      simpa using
        (tendsto_nhdsWithin_of_tendsto_nhds Filter.tendsto_id :
              Filter.Tendsto id (𝓝[>] (0 : ℝ)) _).mul_const <|
          𝔼 σ, r.M σ
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
  let ⟨x, hx⟩ := wit ht.1 c (fun y => hc y _ ht.1 ht.2) r { v }
  exact
    mul_le_mul_of_nonneg_left (hs (Set.mem_univ (x v))) v.place.weight_pos.le |>.trans <| by
      simpa [Real.gaussCharge] using hx
  have cl r : IsClosed <| S r := isClosed_le C₀.continuous_loss.infer1 continuous_const
  let : Nonempty _ := ⟨RingHom.unitTest i⟩
  let ⟨s, hs⟩ :=
    IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed S
      fun r q => by
        use r.prod q
        constructor <;> intro s hs <;>
            simp [S, ExtendedRiemannHypothesis.ColdPrice.Box.loss_prod] at hs ⊢ <;>
          linarith [C₀.nonneg r s, C₀.nonneg q s]
      ne (cl · |>.isCompact) cl
  have eq :
    ∀ {X} [Finite X] L {T : X → _},
      (∀ x, IsIntegral ℤ <| T x) → (C₀.lab s).price.real L (a.emb ∘ T) = H.real L T
  intro X _ L T hi
  rcases eq_or_ne T 0 with rfl | hn
  simp
  let ⟨M, this⟩ := RingHom.exists_arch i T
  exact
    le_antisymm (C₀.upper _ _ hi)
      (sub_nonpos.mp (Set.mem_iInter.mp hs <| .mk X L T hn hi M this))
  use
    .mk B a (C₀.lab s) _ _ (fun v t => M ..)
      (fun {v t} ht => by simpa [u, ht] using! base t v) fun s => b .. |>.good s |>.generic
  constructor
  exact C₀.good s
  exact fun {v t} => b.infer2 |>.good
  exact @fun v t s X _ L T hT =>
    b.infer2 |>.upper s L hT |>.trans (eq L hT).ge
  intro X _ L T hT g hg
  rw [Cone.PriceAt.scale_real, eq _ hT, eq _ hT]
  rcases eq_or_ne T 0 with rfl | hn
  simp
  have := H.hom L T hg
  rw [H.val_eq_real _ hn, H.val_eq_real _ hn, Real.scaleBot_coe, WithBot.coe_eq_coe] at this
  rw [this, inv_mul_cancel_left₀ hg.ne']
  exact fun v t => ⟨_, b.infer2 |>.compact, hr t v, b.infer2 |>.continuous_price⟩
  intro X _ L T hN hi m h V t ht
  rw [eq _ hi]
  let r : RingHom.Test i := .mk X L T hN hi m h
  have := hn t _ ⟨r, V, rfl⟩
  let N := n t
  unfold Real.gaussCharge at this
  rw [N.sub, N.const, N.sum.infer1, sub_nonneg, show u t = t from if_pos ht] at this
  refine le_trans (le_of_eq <| rfl.sum_congr fun v _ => ?_) this
  erw [hm t v _ <| b t v |>.continuous_loss r, N.mul]
  rfl
