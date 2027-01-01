-- Adapted from the FLTspeedrun source-token proof for Lean 4.38 and the Lines rules.
import OAI.NumberTheory.Beal.Cone.PriceModel
noncomputable section
  -- Omitted unused declarations for ShortFLT, adapted from OpenAI.
abbrev _root_.MvPolynomial.coeff {σ R} [CommSemiring R] m (p : MvPolynomial σ R) :=
  AddMonoidAlgebra.coeff p
    m
      -- Revised for ShortFLT9, adapted from OpenAI.
      -- Revised for ShortFLT9, adapted from OpenAI.
variable {ν₂} {J ν₁ : Type}
noncomputable section
def _root_.Gauss.intPoly ν A [Field A] : Subring <| MvPolynomial ν A :=
  MvPolynomial.map (integralClosure ℤ A).toSubring.subtype |>.range
variable [Field J] [Finite ν₁] {v : AbsoluteValue J ℝ} (p : v.FlexPrice ν₂) (L)
  {T : ν₁ → J}
theorem _root_.Membership.mem.intPoly_coeff {f} (hf : f ∈ Gauss.intPoly ν₂ J) d :
    IsIntegral ℤ <| f.coeff d := by
  obtain ⟨g, rfl⟩ := hf
  exact g.coeff d |>.2
theorem _root_.Gauss.intPoly_C {x} : IsIntegral ℤ x → MvPolynomial.C x ∈ Gauss.intPoly ν₂ J :=
  fun hx => ⟨MvPolynomial.C <| .mk x hx, MvPolynomial.map_C.infer2⟩
theorem _root_.Gauss.intPoly_X j : MvPolynomial.X j ∈ Gauss.intPoly ν₂ J :=
  .intro _ <| MvPolynomial.map_X ..
open Topology
theorem _root_.Gauss.real_tpow (hT : T ≠ 0) n :
    p.real (L.pow n) (n.tpow T) = n * p.real L T := by simp_all [p.real_tpi]
theorem _root_.Gauss.real_smul {c} (hc : c ≠ 0) (hT : T ≠ 0) : p.real L (c • T) = Real.log (v c)
    + p.real L T := by
  simpa [p.val_eq_real.infer1 (hc.smul_ne_zero hT), p.val_eq_real.infer1 hT, Real.logBot, hc,
  ← WithBot.coe_add] using p.val_smul L c T
theorem _root_.Real.tendsto_log_linear (h : 0 ≤ L) : Filter.atTop.Tendsto (fun n : ℕ => Real.log
    (n * L + 1) / n) (𝓝 0) := by
  rcases h.eq_or_lt with h | h
  · subst L; simp
  simpa [Function.comp_def, mul_add, mul_comm, h.ne'.inv_mul_cancel_left₀] using
    (Real.tendsto_pow_log_div_mul_add_atTop.infer1 (-L⁻¹) 1 h.ne'.inv_ne_zero).comp
      (Filter.tendsto_atTop_add_const_right _ _ <| tendsto_natCast_atTop_atTop.atTop_mul_const h :
        Filter.Tendsto (fun n : ℕ => n * L + 1) ..)
end
noncomputable section
variable {A : Type} {B₁ ν₃ X} [Field A] [Field B₁] [Finite ν₃] [Finite X]
  {P : X → MvPolynomial ν₃ A} {a₁ b₁ : Gauss.Arena A B₁} {p₁ q₁}
def _root_.Gauss.Arena.poly (a : Gauss.Arena A B₁) (p : Cone.PriceAt B₁) L
    (P : X → MvPolynomial ν₃ A) w :=
  p.price.real L <| a.eval w ∘ P
structure _root_.Layout.PowerCoeff L (P : X → MvPolynomial ν₃ A) ε n d where
  pos : 0 < n
  ne : Finsupp.gaussCoeff (n.tpow P) d ≠ 0
  le {B : Type} [Field B] {a} {p : Cone.PriceAt B} (hg : Gauss.Arena.Good a p) w :
    p.price.real (L.pow n) (a.emb ∘ d.gaussCoeff (n.tpow P)) - d.gaussWt w ≤
      n * a.poly p L P w + n * ε
def _root_.Nat.int_coeff_pow (hi : ∀ x, P x ∈ Gauss.intPoly ..) n d x :
    IsIntegral ℤ <| Finsupp.gaussCoeff (Nat.tpow P n) d x :=
  Membership.mem.intPoly_coeff ((Gauss.intPoly ν₃ A).prod_mem fun _ _ => hi.infer1) <| _
theorem _root_.Gauss.extract_eval (p : Cone.PriceAt B₁) e z w
    (hz : ∀ j, p.av (z j) = Real.exp (-w j)) L (hne : e.eval₂Hom z ∘ P ≠ 0) {ε} (hε : 0 < ε) :
        ∃ n d,
        Layout.PowerCoeff L P ε n d ∧
          n * p.price.real L (MvPolynomial.eval₂Hom e z ∘ P) ≤
            p.price.real (L.pow n) (e ∘ d.gaussCoeff (n.tpow P)) - d.gaussWt w + n * ε := by
  let := Insert.insert 0 L.finite_supp.toFinset
  have hs : this.Nonempty := Finset.insert_nonempty.infer2
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite ν₃
  let m := Finset.univ.sup (P · |>.totalDegree)
  have hl :=
    (Real.tendsto_log_linear m (by positivity)).const_mul (this.flatWidth * Fintype.card ν₃)
  simp at hl
  let ⟨n, hn, hl⟩ := ((Filter.eventually_gt_atTop 0).and (hl.eventually_le_const hε)).exists
  let D := Finset.univ.biUnion (Nat.tpow P n · |>.support)
  have hD : ∀ x, (Nat.tpow P n x).support ⊆ D := by grind
  have hsmall : this.flatWidth * Real.log D.card ≤ n * ε := by
    rcases D.eq_empty_or_nonempty with hd | hd
    simp_all
    positivity
    rw [mul_div_assoc.infer3.symm, mul_assoc, div_le_iff₀' (by positivity)] at hl
    apply le_trans _ hl
    apply mul_le_mul_of_nonneg_left.infer1 <| p.price.width_nonneg _ hs
    refine Real.log_pow.infer2.symm ▸ Real.log_le_log (by positivity) ?_
    exact_mod_cast
      by
      suffices h : ∀ d ∈ D, d.degree ≤ n * m by
        classical
        let (d : D) i : Fin _ :=
          ⟨d.val i,
            Nat.lt_succ_iff.mpr <| Trans.trans Finsupp.le_degree.infer2 (h d d.property)⟩
        simpa using
          Fintype.card_le_of_injective this <| fun d e hde => by
            ext i
            exact congrArg Fin.val (hde.congrFun i)
      intro d hd
      let ⟨x, _, hx⟩ := Finset.mem_biUnion.mp hd
      apply (MvPolynomial.le_totalDegree hx).trans
      apply MvPolynomial.totalDegree_finsetProd.infer2.trans
      apply le_trans <| Finset.sum_le_card_nsmul.infer2 m ?_
      simp
      exact fun _ _ => Finset.le_sup (f := (P · |>.totalDegree)) Finset.mem_univ.infer1
  have hL' := Trans.trans (L.supp_pow n) (by simp [this] : L.supp ⊆ this)
  have dec :
    n.tpow (e.eval₂Hom z ∘ P) = ∑ d : D, d.val.gaussMon z • e ∘ d.val.gaussCoeff (n.tpow P)
  exact funext fun x => by simpa [Finsupp.gaussCoeff] using LE.le.gaussExpand (hD x) e z
  have := hne.tpow_ne_zero n
  rw [dec] at this
  let ⟨d, hne', h⟩ := p.price.exists_term_real hs hL' this
  have := right_ne_zero_of_smul hne'
  rw [dec.symm, Gauss.real_tpow _ _ hne, Gauss.real_smul _ _ (left_ne_zero_of_smul hne') this,
    Fintype.card_coe, Finsupp.mon_radius (w := -w) hz, Real.log_exp, map_neg,
    sub_eq_neg_add.infer2.symm] at h
  have : d.val.gaussCoeff _ ≠ 0 := fun hh =>
    by
    apply this
    rw [hh]
    simp
  use n, d, .mk hn this ?_, by linarith
  intro B' _ a q hg w'
  have := hg.lower w' hs hL' hD this
  rw [show _ ∘ n.tpow P = n.tpow (a.eval w' ∘ P) from funext fun x => by simp [Nat.tpow,tpi],
    Gauss.real_tpow.infer2 <| Ne.eval_ne (hg.inj w') fun h => by simp_all] at this
  exact this.trans (le_rfl.add_le_add hsmall)
theorem _root_.Gauss.Arena.Dominates.eval (h : a₁.Dominates p₁ b₁ q₁) (hg : a₁.Good p₁) L
    (hi : ∀ x, P x ∈ Gauss.intPoly ..) z w (hz : (∀ j, q₁.av (z j) = Real.exp (-w j))) (hne :
        b₁.emb.eval₂Hom z ∘ P ≠ 0) : q₁.price.real L (b₁.emb.eval₂Hom z ∘ P) ≤ a₁.poly p₁ L P w :=
        le_of_forall_pos_le_add fun ε hε => by
  let ⟨n, d, e, h₁⟩ := Gauss.extract_eval.infer2 _ _ hz L hne hε.half_pos
  apply le_of_mul_le_mul_left.infer1 (Nat.cast_pos.mpr e.pos)
  linarith [h (L.pow n) (n.int_coeff_pow hi d), e.le hg w]
theorem _root_.Gauss.Arena.Good.scale (h : a₁.Good p₁) {g} (hg : 0 < g) :
    Gauss.Arena.Good (a₁.scale g) <| p₁.scale hg :=
  ⟨fun w => h.inj.infer1, h.generic.scale hg,
    @fun ν X _ _ w L s hs hL P D hD d hd => by
    have :=
      h.lower (g • w) (by simp_all)
        (by simpa using hL.image_mono : (L.map _).supp ⊆ (s.image (g • ·) : Set Plane)) hD hd
    rw [map_smul, hg.le.bealWidth_scale] at this
    rw [Cone.PriceAt.scale_real, Cone.PriceAt.scale_real]
    field_simp
    assumption⟩
variable {K₁ X₁ : Type} [Fintype X₁]
def _root_.RingHom.anorm (σ : A →+* ℂ) z (P : X₁ → MvPolynomial K₁ A) :=
  ∑ x, ‖σ.eval₂Hom z (P x)‖
open Topology BigOperators
structure _root_.Gauss.Params (K ν : Type) [Field K] [NumberField K] where
  V : Finset <| FinPlace K
  t : ℝ
  ht : 0 < t
  w : ν → ℝ
  (w₁ w₂ : (K →+* ℂ) → FnR ν)
  q : ℝ
  hq : 0 ≤ q
variable [Field K₁] [NumberField K₁] {i : K₁ →+* A} (S : i.System)
def _root_.Gauss.Params.radius (d : Gauss.Params K₁ ν₁) σ j :=
  (d.w₁ σ j - d.w j + d.q * (d.w₂ σ j - d.w j)) / d.t
abbrev _root_.RingHom.System.gaussProfile (ν : Type) :=
  Cone.PriceAt S.B → FnR (FnR ν)
def _root_.RingHom.System.PolynomialFormula (d : Gauss.Params K₁ ν₁) (M : FnR _)
    (f : S.gaussProfile ν₁) c :=
  ∑ v ∈ d.V, v.place.weight * (S.mean v d.t fun s => c - f (S.lab s) d.w) ≤
    𝔼 σ, (d.t * M σ + (f S.cold (d.w₁ σ) - c) + d.q * (f S.cold (d.w₂ σ) - c))
variable {S₁ : i.System} {d M} {f : S₁.gaussProfile ν₁} {g c b} [Finite ν₂] (S₂ : i.System)
def _root_.RingHom.System.gaussBounded (f : S.gaussProfile ν₁) :=
  ∀ v t w, Function.Bdd fun s : S.Ω v t => f (S.lab s) w
theorem _root_.RingHom.System.Core.polynomialFormulaTransfer (hs : S₁.Core) {n} :
    0 < n →
      S₁.PolynomialFormula d (fun σ => n * M σ) g b →
        S₁.gaussBounded g →
          S₁.gaussBounded f →
            (∀ p, S₁.arena.Good p → ∀ w, g p w - b ≤ n * (f p w - c)) →
              S₁.PolynomialFormula d M f c := fun hn h hg hf hfg => hn.le_of_mul_le_mul_left (by
                  apply le_trans.infer1 h.trans.infer1
                  rw [Finset.mul_sum]
                  refine Finset.sum_le_sum fun v _ => ?_
                  rw [mul_left_comm, Mean.mul.infer3.symm]
                  apply mul_le_mul_of_nonneg_left.infer1 v.place.weight_pos.le
                  apply
                    Mean.mono.infer1 ((Real.bddConst.infer1.sub (by solve_by_elim)).smul n)
                      (Real.bddConst.infer1.sub (by solve_by_elim))
                  exact fun s => (by linarith [hfg.infer1 (hs.good s) d.w] : n * (c - _) ≤ b - _)
                  grind [Finset.mul_expect, Finset.expect_le_expect, mul_add, mul_left_comm,
                    add_le_add (le_rfl.add_le_add (hfg _ hs.cold_good _))
                        (mul_le_mul_of_nonneg_left (hfg _ hs.cold_good _) d.hq)])
theorem _root_.Gauss.pf_eps (R : ℝ → FnR _)
    (hR : ∀ σ, Filter.Tendsto (fun xc => R xc σ) (𝓝[>] 0) (𝓝 (M σ)))
    (h : ∀ ε, 0 < ε → S₁.PolynomialFormula d (R ε) f (c - ε)) :
    S₁.PolynomialFormula d M f c := by
  have := tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi 0) ((continuous_sub_left c).tendsto 0)
  simp [RingHom.System.PolynomialFormula, Mean.sub] at *
  refine
    le_of_tendsto_of_tendsto
        (tendsto_finsetSum.infer1 fun v _ => (this.sub tendsto_const_nhds).const_mul.infer1) ?_ <|
      eventually_nhdsWithin_of_forall h
  exact
    (tendsto_finsetSum _ fun σ _ =>
          (((hR σ).const_mul _).add (tendsto_const_nhds.sub this)).add
            ((tendsto_const_nhds.sub this).const_mul _)).const_smul
      _
def _root_.RingHom.System.monProf : Layout Plane ν₂ → (ν₂ → A) → (ν₁ →₀ ℕ) → S₂.gaussProfile ν₁ :=
  fun L T m p w => p.price.real L (S₂.arena.emb ∘ T) - m.gaussWt w
def _root_.RingHom.System.polyProf [Finite ν₁] :
    Layout Plane ν₂ → (ν₂ → MvPolynomial ν₁ A) → S₂.gaussProfile ν₁ := fun L P p =>
  S₂.arena.poly p L P
section
variable (hs : S₁.Core) {X₂} (L : Layout Plane X₂) {P₁ : X₂ → MvPolynomial ν₁ A} [Finite X₂]
include hs
def _root_.RingHom.System.Core.bdd_real T v t :=
    (hs.regular v t).elim fun _ ⟨_, hc⟩ => Continuous.bdd_of_continuous (hc.2 L T)
theorem _root_.RingHom.System.Core.bounded_poly [Finite ν₁] :
    S₁.gaussBounded (S₁.polyProf L P₁) := fun v t _ => hs.bdd_real ..
end
variable {ν : Type} [Field ν₁] [NumberField ν₁]
def _root_.Function.gaussSigned [Neg J] : FnB ν → (ν → J) → ν → J := fun s z j =>
  if s j then -z j else z j
def _root_.Function.gaussReflect (s : FnB ν) : MvPolynomial ν A →+* MvPolynomial ν A :=
  MvPolynomial.C.eval₂Hom (Function.gaussSigned s MvPolynomial.X)
variable [Fintype J] {i₁ : ν₁ →+* A}
theorem _root_.RingHom.System.Core.pf_sign [Finite ν] [Nonempty J] {S : i₁.System}
    (hs : S.Core) L {P : X₁ → MvPolynomial ..} (hP : P ≠ 0)
    (hi : ∀ x, P x ∈ Gauss.intPoly ..) {d M} {sign : J → FnB ν}
    (ha :
      ∀ σ z,
          (∀ j, ‖z j‖ = Real.exp (d.radius (σ.comp i₁) j)) →
            ∏ j, RingHom.anorm σ (Function.gaussSigned (sign j) z) P ≤
              Real.exp (Fintype.card J * M (σ.comp i₁))) :
    S.PolynomialFormula d M (S.polyProf L P) <| S.polyProf L P S.cold d.w := by
  classical
  have ev {Y} [Field Y] s (e : A →+* Y) (z : ν → Y) f :
    e.eval₂Hom z (Function.gaussReflect s f) =
      MvPolynomial.eval₂Hom e (Function.gaussSigned s z) f := by
    simp only [Function.gaussReflect, MvPolynomial.coe_eval₂Hom, ← MvPolynomial.eval₂_assoc]
    congr
    funext j
    unfold Function.gaussSigned
    split <;> simp
  have tw s : Function.gaussReflect s ∘ Function.gaussReflect s ∘ P = P := by
    funext
    simp only [Function.comp_apply, Function.gaussReflect, MvPolynomial.coe_eval₂Hom,
      ← MvPolynomial.eval₂_assoc]
    convert MvPolynomial.eval₂_eta.infer1 using 2
    funext j
    unfold Function.gaussSigned
    split <;> simp [*]
  have nz s : Function.gaussReflect s ∘ P ≠ 0 := fun h => hP <| by rw [← tw s, h]; rfl
  let R j := Function.gaussReflect (sign j) ∘ P
  let Q := tpi R
  let H := Layout.pi (Function.const J L)
  have hh s x : Function.gaussReflect s (P x) ∈ Gauss.intPoly .. := by
    rw [Function.gaussReflect, le_rfl.gaussExpand]
    refine
      Gauss.intPoly.infer2 |>.sum_mem fun d _ =>
        Gauss.intPoly .. |>.mul_mem ?_ (Gauss.intPoly_C ((hi x).intPoly_coeff _))
    refine Gauss.intPoly.infer2 |>.prod_mem fun j _ => Gauss.intPoly .. |>.pow_mem ?_ _
    unfold Function.gaussSigned
    split <;> simp [Gauss.intPoly_X]
  have hmul p (hg : S.arena.Good p) w :
    S.polyProf H Q .. = Fintype.card J * S.polyProf L P p w
  rw [RingHom.System.polyProf, Gauss.Arena.poly,
    (funext fun _ => by simp [Q] : S.arena.eval w ∘ Q = tpi (S.arena.eval w ∘ R ·)),
    p.price.real_tpi _ fun j => Ne.eval_ne (hg.inj _) (nz _)]
  change ∑ j, Gauss.Arena.poly .. = _
  have le s f (hn : Function.gaussReflect s ∘ f ≠ 0) (hi : ∀ x, f x ∈ Gauss.intPoly ..) :
    S.arena.poly p L (Function.gaussReflect s ∘ f) w ≤ S.arena.poly p L f w := by
    have : S.arena.eval w ∘ Function.gaussReflect s ∘ f = MvPolynomial.eval₂Hom .. ∘ f
    ext
    apply ev
    rw [Gauss.Arena.poly, this]
    apply (by tauto : Gauss.Arena.Dominates ..).eval hg L hi
    simp [Function.gaussSigned, apply_ite, hg.generic.av_x]
    grind [Ne.eval_ne, hg.inj]
  have he s :
    S.arena.poly p L (Function.gaussReflect s ∘ P) w = S.arena.poly p L P w := by
    apply le_antisymm (le s _ (nz s) hi)
    grind
  simp [he, RingHom.System.polyProf]
  have : Q ≠ 0 := by
    choose x hx using fun j => Function.ne_iff.mp (nz (sign j))
    exact Function.ne_iff.mpr ⟨x, Finset.prod_ne_zero_iff.mpr <| fun j _ => hx j⟩
  refine
    hs.polynomialFormulaTransfer (b := S.polyProf H Q S.cold d.w)
      (by positivity : 0 < (Fintype.card J : ℝ)) ?_ (hs.bounded_poly H (P₁ := Q))
      hs.bounded_poly.infer1 fun p hg w => ?_
  swap
  rw [hmul p hg, hmul _ hs.cold_good, mul_sub]
  refine Gauss.pf_eps (fun _ σ => Fintype.card J * M σ) (by simp) fun ε hε => ?_
  let ⟨n, m, e, h⟩ :=
    Gauss.extract_eval.infer2 _ _ (hs.cold_good.generic.av_x d.w) H
      (this.eval_ne (hs.cold_good.inj d.w)) hε.half_pos
  let r := S.monProf (H.pow n) (m.gaussCoeff (n.tpow Q)) m
  refine
    hs.polynomialFormulaTransfer (g := r) (b := r S.cold d.w) (Nat.cast_pos.mpr e.pos) ?_
      (fun v t _ => (hs.bdd_real ..).sub Real.bddConst.infer1) hs.bounded_poly.infer1 ?_
  simp [RingHom.System.PolynomialFormula, r, RingHom.System.monProf]
  apply
    hs.pf (M := fun σ => n * (Fintype.card J * M σ) - m.gaussWt (d.radius σ)) _ e.ne
        (n.int_coeff_pow (fun _ => Gauss.intPoly.infer2 |>.prod_mem fun _ _ => hh.infer2) m)
        fun σ => by
          rw [Real.exp_sub, le_div_iff₀' (by positivity)]
          let := Insert.insert m <| Finset.univ.biUnion ((Nat.tpow Q n) · |>.support)
          have hs x : (n.tpow Q x).support ⊆ this := by grind
          let r := d.radius (σ.comp i₁)
          have aux d s (hd : d ∈ s) C (a : (ν →₀ ℕ) → (n.Fin → (J → X₁)) → ℂ)
            (h :
              ∀ z, (∀ j, ‖z j‖ = Real.exp (r j)) → ∑ x, ‖∑ e ∈ s, e.gaussMon z * a e x‖ ≤ C) :
            Real.exp (d.gaussWt r) * ∑ x, ‖a d x‖ ≤ C := by
            induction s using Finset.strongInductionOn generalizing a C with
            | _ s ih =>
              by_cases hs : ∃ e ∈ s, e ≠ d
              let ⟨e, he, hed⟩ := hs
              let ⟨j, hj⟩ := ((by grind) : ∃ j, e j ≠ d j)
              have : (e j : ℂ) - d j ≠ 0 := by simp [sub_ne_zero, hj]
              let z := Complex.exp (Real.pi * Complex.I / (e j - (d j)))
              let g x := if x = j then z else 1
              have hg j : ‖g j‖ = 1 := by simp [g, apply_ite Norm.norm, z, Complex.div_re,
                  Complex.norm_exp]
              have val m : Finsupp.gaussMon m g = z ^ m j
              · simp [Finsupp.gaussMon] <;> simp_all [g]
              have hge : e.gaussMon g = -d.gaussMon g
              rw [val, val, neg_one_mul.infer1.symm, Complex.exp_pi_mul_I.symm,
                Complex.exp_nat_mul.infer2.symm, Complex.exp_nat_mul.infer2.symm,
                Complex.exp_add.infer2.symm]
              congr 1
              field_simp
              ring
              let b m x := (d.gaussMon g + m.gaussMon g) * a m x
              have : ‖d.gaussMon g‖ = 1 := by simp [Finsupp.gaussMon, Finsupp.prod, hg]
              apply le_of_mul_le_mul_left _ two_pos
              convert ih _ he.erase_ssubset (by grind) _ b ?_ using 1
              norm_num [b, ← two_mul, this, Finset.mul_sum.infer3.symm]
              ring
              intro z hz
              rw [two_mul]
              apply le_trans.infer1 <| add_le_add (h z hz) <| h (g * z) <| by simp [hg, hz]
              rw [Finset.sum_add_distrib.symm]
              refine Finset.sum_le_sum fun x _ => ?_
              rw [Finset.sum_erase_eq_sub he, show b .. = 0 by simp [b, hge],
                MulZeroClass.mul_zero, sub_zero]
              conv_rhs => rw [← one_mul ‖_‖, this.symm, norm_mul.infer2.symm]
              apply le_of_eq_of_le _ norm_add_le.infer2
              simp_rw [Finset.mul_sum, Finset.sum_add_distrib.symm]
              congr with m
              simp [Finsupp.gaussMon, mul_pow, b]
              ring
              have : s = { d } := by grind
              subst s
              let : ν → ℂ := fun xc => Real.exp (r xc)
              have hz j : ‖this j‖ = Real.exp (r j) := by simp [this]
              simpa [← d.mon_radius (f := normHom) (x := this) hz, Finset.mul_sum] using h this hz
          apply aux m this Finset.mem_insert_self.infer2 ..
          intro z hz
          trans σ.anorm z (n.tpow Q)
          swap
          have :=
            pow_le_pow_left₀
              (by
                unfold RingHom.anorm
                positivity)
              (ha σ z hz) n
          simp only [Fin.prod_const.infer2.symm, RingHom.anorm, Fintype.prod_sum] at this
          simpa [RingHom.anorm, ev, Real.exp_nat_mul, Q, R] using this
          refine Finset.sum_le_sum fun x _ => ?_
          rw [LE.le.gaussExpand <| hs x, this.sum_attach.infer1.symm]
          rfl
        _ d.ht |>.trans_eq
  rw [Finset.mul_expect]
  congr with σ
  rw [mul_sub, ← smul_eq_mul d.t (m.gaussWt _), map_smul.infer3.symm,
    (funext fun _ => by simp [Gauss.Params.radius, d.ht.ne'.mul_div_cancel₀.infer1] :
      d.t • d.radius σ = d.w₁ σ - d.w + d.q • (d.w₂ σ - d.w)),
    map_add, map_sub, map_smul, map_sub]
  ring
  unfold r
  intro p hp w
  have := e.le hp w
  dsimp only [RingHom.System.monProf, RingHom.System.polyProf, Gauss.Arena.poly,
    Gauss.Arena.eval] at this ⊢
  linarith
