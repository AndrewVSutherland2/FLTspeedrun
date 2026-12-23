-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.Gauss.Core
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.FlexTopology
import OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Support

noncomputable section

/-! Polynomials with integral coefficients. -/

namespace OAI.NumberTheory.Beal.Gauss
section
open MvPolynomial
def intPoly («ν» A : Type) [Field A] : Subring <| MvPolynomial «ν» A :=
  map (integralClosure ℤ A).toSubring.subtype |>.range

variable {«ν» A} [Field A]
theorem intPoly_coeff {f } (hf : f ∈ intPoly «ν» A) d :
    IsIntegral ℤ <| f.coeff d := by
  obtain ⟨g, rfl⟩ := hf
  exact g.coeff d |>.2

theorem intPoly_C {x } (hx : IsIntegral ℤ x) : «C» x ∈ intPoly «ν» A := ⟨«C» mk x hx, map_C ..⟩
theorem intPoly_X j : «X» j ∈ intPoly «ν» A := mk _ map_X ..
end

/-! Power and limit conveniences for price arguments. -/

open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor Filter
  Topology
section
variable {«S» K «X»} [Field K] [Finite «X»] {v : AbsoluteValue K ℝ}
  (p : FlexPrice «S» v) (L) {«T» : «X» → K}
theorem real_tpow (hT : «T» ≠ 0) n : p.real F L.pow n G tpow «T» n = n * p.real L «T» := by
  simp [tpow, Layout.pow, p.real_tpi _ k hT]

theorem real_smul {c } : c ≠ 0 → «T» ≠ 0 → p.real L (c • «T») = Real.log F v c + p.real L «T» := by
  intro hc hT
  have h := p.val_smul L c «T»
  rwa [p.val_eq_real _ <| smul_ne_zero hc hT, p.val_eq_real _ hT,
    logBot, ite_eq_right <| v.eq_zero.not.mpr hc, ← WithBot.coe_add, WithBot.coe_eq_coe] at h
end

theorem tendsto_log_linear d (h : Z d) :
    Tendsto (fun n : ℕ => Real.log u M n d / n) atTop <| 𝓝 0 := by
  rcases h.eq_or_lt with h | h
  subst d; simp
  simpa  [Function.comp_def, mul_add, mul_comm .., inv_mul_cancel_left₀ h.ne'] using
    (Real.tendsto_pow_log_div_mul_add_atTop _ (-d⁻¹) 1 <| inv_ne_zero h.ne').comp
      (tendsto_atTop_add_const_right _ _
      <| tendsto_natCast_atTop_atTop.atTop_mul_const h : Tendsto (fun n : ℕ => u M n d) ..)

/-- Regularization: an inequality up to sublinear (here logarithmic) error. -/
theorem le_of_power {a b d } (hd : Z d) c
    (h : ∀ n : ℕ, OVal n → n * a ≤ n * b + c * Real.log u M n d) : a ≤ b := by
  have h' := tendsto_const_nhds (x := b) |>.add <| tendsto_log_linear d hd |>.const_mul c
  simp at h'
  apply ge_of_tendsto h'
  filter_upwards [eventually_gt_atTop 0] with n hn
  apply le_of_mul_le_mul_left _ <| Nat.cast_pos  |>.mpr hn
  apply h n hn |>.trans
  rw [mul_add, mul_left_comm .., mul_div_cancel₀ _ <| by positivity]
end OAI.NumberTheory.Beal.Gauss
end

noncomputable section
namespace OAI.NumberTheory.Beal.Gauss
section
open Cone OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor Filter
  Topology
variable {A «B» «ν» «X»} [Field A] [Field «B»] [Finite «ν»] [Finite «X»]
/-- Polynomial tensor price. -/
def poly (a : Arena A «B») (p : PriceAt «B») L
    («P» : «X» → MvPolynomial «ν» A) «w» := p.price.real L <| a.eval «w» ∘ «P»

variable {«P» : «X» → MvPolynomial «ν» A} {L}
/-- Witness: lower coefficient-price estimate at every good price. -/
structure PowerCoeff L («P» : «X» → MvPolynomial «ν» A)
    ε n d  where
  pos : OVal n
  ne : coeff G tpow «P» n d ≠ 0
  le {«B» : Type} [Field «B»] {a } {p : PriceAt «B»} (hg : Good a p) «w» :
    p.price.real F L.pow n (a.emb ∘ coeff G tpow «P» n d) - wt d «w» ≤
      n * poly a p L «P» «w» + n * ε

omit [Finite «ν»] [Finite «X»] in
theorem int_coeff_pow (hi : Q x «P» x ∈ intPoly ..) n d
    x : IsIntegral ℤ <| coeff G tpow «P» n d x :=
  intPoly_coeff (intPoly «ν» A |>.prod_mem μ _ _ hi _) _

omit [Finite «ν»] [Finite «X»] in
theorem eval_pow (f : MvPolynomial .. →+* «B») n : f ∘ tpow «P» n = tpow (f ∘ «P») n := by
  funext ; simp

theorem small_overhead («P»: «X» → MvPolynomial «ν» A) {c ε}: Z c → OVal ε → E n OVal n ∧ E D (Q x
    (tpow «P» n x).support ⊆ D) ∧ c * Real.log D.card ≤ n * ε:= by
  intro hc hε
  classical
  let := Fintype.ofFinite «X»
  let := Fintype.ofFinite «ν»
  let m := Finset.univ.sup («P» · |>.totalDegree)
  have hl := (tendsto_log_linear m <| by positivity).const_mul <| c*Fintype.card «ν»
  simp at hl
  obtain ⟨n,hn,hl⟩ := (eventually_gt_atTop 0 |>.and <| hl.eventually_le_const hε).exists
  let D := Finset.univ.biUnion (tpow «P» n · |>.support)
  use n, hn, D, names x d hd Finset.mem_biUnion.mpr receipt x F Finset.mem_univ _ hd
  rcases D.eq_empty_or_nonempty with hd | hd
  rw [hd, Finset.card_empty, Nat.cast_zero, Real.log_zero, mul_zero]; positivity
  rw [← mul_div_assoc, mul_assoc, div_le_iff₀' <| by positivity] at hl
  apply le_trans _ hl
  apply mul_le_mul_of_nonneg_left _ hc
  rw [← Real.log_pow]
  apply Real.log_le_log
  exact_mod_cast hd.card_pos
  exact_mod_cast by
    apply Finsupp.card_le_of_degree_le
    intro d hd
    obtain ⟨x,_,hx⟩ := Finset.mem_biUnion.mp hd
    calc
    _ ≤ (tpow «P» ..).totalDegree := MvPolynomial.le_totalDegree hx
    _ ≤ S j V «P» _ totalDegree := MvPolynomial.totalDegree_finsetProd ..
    _ ≤ S _j m:= Finset.sum_le_sum μ j _ Finset.le_sup (f:= («P» · |>.totalDegree))
        <| Finset.mem_univ _
    _ = _ := by simp

theorem extract_eval (p : PriceAt «B») e z
    «w» (hz : Q j p.av F z j = Real.exp (-«w» j)) L
    (hne : MvPolynomial.eval₂Hom e z ∘ «P» ≠ 0) {ε } : OVal ε → ∃ n d, PowerCoeff L «P» ε n d ∧
      n * p.price.real L (MvPolynomial.eval₂Hom e z ∘ «P») ≤
      p.price.real F L.pow n (e ∘ coeff G tpow «P» n d) - wt d «w» + n * ε := by
  intro hε
  classical
  let s := insert 0 L.finite_supp.toFinset
  have hs : s.Nonempty := Finset.insert_nonempty ..
  obtain ⟨n,hn,D,hD,hsmall⟩ := small_overhead «P» G p.price.width_nonneg _ hs hε
  have hL' := L.supp_pow n |>.trans (by simp [s] : L.supp ⊆ s)
  have dec : MvPolynomial.eval₂Hom e z ∘ tpow «P» n =
      ∑ d : D, mon d.val z • e ∘ coeff G tpow «P» n d.val
  funext x
  rw [Finset.sum_apply]
  exact expand F hD x ..
  rw [eval_pow] at dec
  have hnz := tpow_ne_zero hne n
  rw [dec] at hnz
  obtain ⟨d,hne',h⟩ := p.price.exists_term_real hs hL' hnz
  have hd : e ∘ coeff _ d.val ≠ 0 := ν h by
    apply hne'
    rw [h, smul_zero]
  rw [← dec, real_tpow _ _ hne, real_smul _ _ ν h by
    apply hne'
    rw [h, zero_smul] hd, Fintype.card_coe,
    mon_radius  («w» := -«w») hz, Real.log_exp, map_neg, ← sub_eq_neg_add] at h
  have hcoeff : coeff _ d.val ≠ 0 := ν hh by
    apply hd
    rw [hh]; funext; exact map_zero _
  use n, d, .«mk» hn hcoeff J, h.trans <| by gcongr
  intro B' _ a q hg w'
  have h' := hg.lower w' hs hL' hD hcoeff
  rw [eval_pow, real_tpow _ _ <| eval_ne F hg.inj w' ν h by
    apply hne
    rw [h]; funext; exact map_zero _] at h'
  exact h'.trans <| add_le_add le_rfl hsmall

variable {a b : Arena A «B»} {p q : PriceAt «B»}
section
variable (h : Dominates a p b q)
include h
theorem Dominates.eval (hg : Good a p) L
    (hi : Q x «P» x ∈ intPoly ..) z «w» : (Q j q.av F z j = Real.exp (-«w» j)) →
        MvPolynomial.eval₂Hom b.emb z ∘ «P» ≠ 0 → q.price.real L
        (MvPolynomial.eval₂Hom b.emb z ∘ «P») ≤ poly a p L «P» «w» :=
  by
  intro hz hne
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨n,d,e,h₁⟩ := extract_eval _ _ _ _ hz L hne <| half_pos hε
  apply le_of_mul_le_mul_left _ <| Nat.cast_pos  |>.mpr e.pos
  linarith  [h₁, h F L.pow n <| int_coeff_pow hi n d, e.le hg «w»]

theorem Dominates.poly_le (hp : Good a p) (hq : Good b q)
    L (hP : «P» ≠ 0) (hi : Q x «P» x ∈ intPoly ..) «w» :
    poly b q L «P» «w» ≤ poly a p L «P» «w» :=
  h.eval hp L hi _ _ F hq.generic.av_x «w» <| eval_ne F hq.inj «w» hP
end

theorem Good.scale (h : Good a p) {g } (hg : OVal g) : Good F a.scale g <| p.scale hg where
  inj «w» := h.inj _
  generic := h.generic.scale hg
  lower := by
    classical
    intro «ν» «X» _ _ «w» L s hs hL «P» D hD d hd
    have h' := h.lower (g • «w») F hs.image _ (by
      simpa   using Set.image_mono hL : V L.map _ supp ⊆ (s.image (g • ·) : Set Plane)) hD hd
    rw [map_smul, width_scale _ hg.le] at h'
    rw [PriceAt.scale_real, PriceAt.scale_real]
    apply le_of_mul_le_mul_left _ hg
    rwa [mul_sub, mul_inv_cancel_left₀ hg.ne', mul_add, mul_inv_cancel_left₀ hg.ne',
      ← mul_assoc]
end

section
open Cone OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
variable {A K «ν» «X» : Type} [Field A] [Field K]
    {i}

theorem pow_opp m n : m ≠ n → ∃ z : ℂ, ‖z‖ = 1 ∧ z ^ m = -z ^ n := by
  intro h
  wlog h' : n < m
  obtain ⟨z,hz,e⟩ := this n m h.symm <| le_of_not_gt h' |>.lt_of_ne h
  exact receipt _ hz by rw [e, neg_neg]
  have hn : OVal m - n
  omega
  obtain ⟨z,e⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : ℂ) hn
  use z
  constructor
  apply pow_left_inj₀ F norm_nonneg z zero_le_one hn.ne' |>.mp
  rw [← norm_pow, e]; simp
  rw [← Nat.sub_add_cancel h'.le, pow_add, e, neg_one_mul]

theorem cauchy_aux [Fintype «X»] r d s (hd : d ∈ s)
    «C» (a : («ν» →₀ ℕ) → «X» → ℂ)
    (h : Q z (Q j ‖z j‖ = Real.exp F r j) →
      S x ‖∑ e ∈ s, mon e z * a e x‖ ≤ «C») :
    Real.exp G wt d r * S x ‖a d x‖ ≤ «C» := by
  classical
  induction s using Finset.strongInductionOn generalizing a «C» with
  | _ s ih =>
  by_cases hs : ∃ e ∈ s, e ≠ d
  obtain ⟨e,he,hed⟩ := hs
  obtain ⟨g,hg,hge⟩ : ∃ g : «ν» → ℂ, (Q j ‖g j‖ = 1) ∧ mon e g = -mon d g
  classical
  obtain ⟨j,hj⟩ := (by grind : E j e j ≠ d j)
  obtain ⟨z,hz,p⟩ := pow_opp _ _ hj
  let g x := if x = j then z else 1
  use g
  constructor
  intro
  unfold g; split <;> simp [hz]
  have val m : mon m g = z ^ m j
  rw [mon, Finsupp.prod, Finset.prod_eq_single j]
  simp [g]
  intro x _ hx; simp [g, hx]
  intro hed; simp at hed; simp [hed]
  rw [val, val, p]
  let b m x := (mon d g + mon m g) * a m x
  have ng : ‖mon d g‖ = 1
  simp [mon, Finsupp.prod, norm_prod, hg]
  have nb x : ‖b d x‖ = 2 * ‖a d x‖
  unfold b; rw [← two_mul, norm_mul, norm_mul, ng]; norm_num
  apply le_of_mul_le_mul_left _ (by norm_num : T 0 ℝ < 2)
  rw [mul_left_comm 2, Finset.mul_sum]
  simp_rw [← nb]
  apply ih _ F Finset.erase_ssubset he <| Finset.mem_erase.mpr mk hed.symm hd
  intro z hz
  have hz' j : ‖ M g z j‖ = Real.exp F r j
  simp [hg, hz]
  rw [two_mul]
  apply le_trans _ <| add_le_add G h z hz <| h _ hz'
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x _
  simpa [(by
    rw [Finset.sum_erase_eq_sub he, show b .. = 0 by simp [b, hge], mul_zero, sub_zero,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro m _
    rw [mon_mul]; ring :
      ∑ m ∈ s.erase e, mon m z * b m x =
        mon d g * ∑ m ∈ s, mon m z * a .. + ∑ m ∈ s, mon m M g z * a ..)] using norm_add_le
          .. |>.trans_eq <| by rw [norm_mul, ng, one_mul]
  push Not at hs
  have : s = {d}
  ext; simp; exact mk F hs _ by rintro rfl; assumption
  subst s
  let z : «ν» → ℂ := (Real.exp <| r ·)
  have hz j : ‖z j‖ = Real.exp F r j
  simp [z]
  have nz : ‖mon d z‖ = Real.exp _ := mon_radius (f := normHom) (x := z) hz d
  simpa [nz, Finset.mul_sum] using h z hz

variable [Fintype «X»]
def anorm (σ : A →+* ℂ) z («P» : «X» → MvPolynomial «ν» A) :=
  S x ‖MvPolynomial.eval₂Hom σ z <| «P» x‖
theorem anorm_nonneg σ z («P» : «X» → MvPolynomial «ν» A) :
    Z anorm σ z «P» := Finset.sum_nonneg μ _ _ norm_nonneg _
theorem anorm_tpi {«J» } [Fintype «J»] [DecidableEq «J»] σ
    z («P» : «J» → «X» → MvPolynomial «ν» A) : anorm σ z F tpi «P» = ∏ j, anorm σ z F «P» j := by
  simp [anorm, Fintype.prod_sum, tpi, norm_prod]

/-- Archimedean hypothesis on a polynomial tensor. -/
def PolyArch i («P» : «X» → MvPolynomial «ν» A) (r : (K →+* ℂ) → «ν» → ℝ) («M» : (K →+* ℂ) → ℝ) :=
  R σ z (Q j ‖z j‖ = Real.exp G r F σ.comp i j) →
    anorm σ z «P» ≤ Real.exp w «M» σ.comp i

end

section
open Cone OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
  OAI.NumberTheory.Transcendence.Arith Filter Topology
open scoped BigOperators
structure Params (K «ν» : Type) [Field K] [NumberField K] where
  «V» : Finset <| FinPlace K
  t : ℝ
  ht : OVal t
  «w» : «ν» → ℝ
  w₁ : (K →+* ℂ) → «ν» → ℝ
  w₂ : (K →+* ℂ) → «ν» → ℝ
  q : ℝ
  hq : Z q

variable {K A «ν»} [Field K] [NumberField K] [Field A]
  {i : K →+* A}

def Params.radius (d : Params K «ν») σ j :=
  (d.w₁ σ j - d.w j + d.q * (d.w₂ σ j - d.w j)) / d.t
section
variable («S» : System i)
abbrev Profile («ν» : Type) := PriceAt S.B → («ν» → ℝ) → ℝ

/-- product formula inequality anchored at `c` (typically the distinguished cold price).
The profile `f` specifies prices at different weights. -/
def PolynomialFormula (d : Params K «ν»)
    («M» : (K →+* ℂ) → ℝ) (f : Profile «S» «ν») (c : ℝ)  :=
  ∑ v ∈ d.V, v.place.weight * S.mean v d.t (ν s c - f F S.lab s d.w) ≤
    𝔼 σ, B B M d.t F «M» σ C G f S.cold F d.w₁ σ c M d.q C G f S.cold F d.w₂ σ c
end

variable {«S» : System i} {d «M»}
  {f g : Profile «S» «ν»} {c b}
def Bounded («S»: System i) (f: Profile «S» «ν»):= ∀ v t «w»,Mean.Bdd fun s: S.Ω v t => f F S.lab
    s «w»
theorem PolynomialFormula.transfer (hs : Core «S») {n } : OVal n → PolynomialFormula «S» d (ν σ n
    * «M» σ) g b → Bounded «S» g → Bounded «S» f → (Q p Good S.arena p → Q «w» g p «w» - b ≤ n
        * C G f p «w» c) → PolynomialFormula «S» d «M» f c:= by
  intro hn h hg hf hfg
  apply le_of_mul_le_mul_left _ hn
  apply le_trans _ <| h.trans ..
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro v _
  rw [mul_left_comm n, ← Mean.mul]
  apply mul_le_mul_of_nonneg_left _ v.place.weight_pos.le
  apply Mean.mono _ F V V Mean.Bdd.const _ sub Res hf smul n
    <| Mean.Bdd.const _ |>.sub <| hg ..
  intro s
  change n * C c _ ≤ b - _
  rw [← neg_sub, mul_neg, ← neg_sub <| g .., neg_le_neg_iff]
  exact hfg _ F hs.good s _
  rw [Finset.mul_expect]
  apply Finset.expect_le_expect
  intro σ _
  rw [mul_add, mul_add, mul_left_comm .., mul_left_comm n d.q]
  exact add_le_add G add_le_add le_rfl W hfg _ hs.cold_good _
    <| mul_le_mul_of_nonneg_left W hfg _ hs.cold_good _ d.hq

theorem pf_limit {I : Type} (l : Filter I) [l.NeBot]
    («R» : I → (K →+* ℂ) → ℝ) («F» : I → Profile ..) «C»
    (hR : Q σ Tendsto («R» · σ) l <| 𝓝 <| «M» σ)
    (hF : Q «w» Tendsto («F» · S.cold «w») l <| 𝓝 <| f S.cold «w»)
    (hv : Q v Tendsto (ν j S.mean v d.t ν s «F» j F S.lab s d.w) l
      <| 𝓝 <| S.mean v d.t ν s f F S.lab s d.w)
    (hC : Tendsto «C» l <| 𝓝 c)
    (h: tail j l PolynomialFormula «S» d F «R» j F «F» j
        <| «C» j): PolynomialFormula «S» d «M» f c:= by
  simp only [PolynomialFormula, Mean.sub, Mean.const, Finset.expect] at *
  apply le_of_tendsto_of_tendsto _ _ h
  exact tendsto_finsetSum _ μ v _ V hC.sub F hv v const_mul _
  exact (tendsto_finsetSum _ μ σ _ (hR σ |>.const_mul _ |>.add <| hF _ |>.sub hC).add
      <| hF _ |>.sub hC |>.const_mul _
    ).const_smul _

theorem pf_eps («R» : ℝ → (K →+* ℂ) → ℝ) (hR : Q σ Tendsto («R» · σ) (𝓝[>] 0) <| 𝓝 <| «M» σ)
    (h: Q ε OVal ε → PolynomialFormula «S» d F «R» ε f C c ε): PolynomialFormula «S» d «M» f c := by
  apply pf_limit _ «R» _ _ hR (k tendsto_const_nhds) k tendsto_const_nhds
  simpa using (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id : Tendsto (fun ε : ℝ => ε) _ <| 𝓝
    0).const_sub c
  exact eventually_nhdsWithin_of_forall h

namespace System
variable {«X»} [Finite «X»]
variable («S» : System i)
def monProf : Layout Plane «X» → («X» → A) → («ν» →₀ ℕ) → Profile «S» «ν» :=
  fun L «T» m p «w» => p.price.real L (S.arena.emb ∘ «T») - wt m «w»
def polyProf [Finite «ν»] : Layout Plane «X» → («X» → MvPolynomial «ν» A) → Profile «S» «ν» :=
  names L «P» p poly S.arena p L «P»
end System

namespace Core
variable (hs : Core «S»)
include hs
variable {«X» «T»} (L : Layout Plane «X») (m : «ν» →₀ ℕ)
    {«P» : «X» → MvPolynomial «ν» A}

section
variable [Finite «X»]
theorem bdd_real «T» v t :
    Mean.Bdd fun s : S.Ω v t => S.lab s |>.price.real L «T» := by
  obtain ⟨_,_,_,hc⟩ := hs.regular ..
  exact Mean.bdd_of_continuous <| hc ..

theorem bounded_poly [Finite «ν»] : Bounded «S» <| S.polyProf L «P» :=
  names v t _ hs.bdd_real ..
end

variable [Fintype «X»]
theorem pf_mon (hne : «T» ≠ 0) (hi : Q x IsIntegral ℤ <| «T» x)
    (ha : Arch i «T» ν σ «M» σ - wt m F d.radius σ) :
    PolynomialFormula «S» d «M» W S.monProf L «T» m <| S.monProf L «T» m S.cold d.w := by
  simp  [PolynomialFormula, System.monProf, sub_sub_sub_cancel_right]
  apply hs.pf L hne hi ha _ d.ht |>.trans_eq
  rw [Finset.mul_expect]
  apply Finset.expect_congr rfl
  intro σ _
  rw [mul_sub, ← smul_eq_mul d.t <| wt m _, ← map_smul, (by
    funext ; simp [Params.radius, mul_div_cancel₀ _ d.ht.ne'] : d.t • d.radius σ = d.w₁ σ - d.w +
      d.q • C F d.w₂ σ d.w),
    map_add, map_sub, map_smul, map_sub]
  ring

theorem pf_poly [Finite «ν»] : «P» ≠ 0 → (Q x «P» x ∈ intPoly ..) → PolyArch i «P» d.radius «M» →
    PolynomialFormula «S» d «M» G S.polyProf L «P» (S.polyProf L «P» S.cold d.w) :=
  by
  intro hne hi ha
  apply pf_eps G Function.const _ «M» k tendsto_const_nhds
  intro ε hε
  obtain ⟨n,m,e,h⟩ := extract_eval _ _ _ _ F hs.cold_good.generic.av_x d.w L
    G eval_ne F hs.cold_good.inj d.w hne <| half_pos hε
  apply PolynomialFormula.transfer hs F Nat.cast_pos.mpr e.pos
      (hs.pf_mon _ m e.ne W int_coeff_pow hi n m <| by
      classical
      intro σ
      rw [Real.exp_sub, le_div_iff₀' <| Real.exp_pos _]
      let s := insert m <| Finset.univ.biUnion (G tpow «P» n · |>.support)
      have hs x : V G tpow «P» n x support ⊆ s := μ _ hx Finset.mem_insert_of_mem
        <| Finset.mem_biUnion.mpr receipt x F Finset.mem_univ _ hx
      apply cauchy_aux _ m s Res Finset.mem_insert_self ..
      intro z hz
      apply le_trans _ <| (by
        intro σ z hz
        simp only [tpow, anorm_tpi, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin, Real.exp_nat_mul]
        exact pow_le_pow_left₀ Res anorm_nonneg W ha σ z hz n : PolyArch i
            G tpow «P» n d.radius (n * «M» ·)) σ z hz
      refine Finset.sum_le_sum μ x _ le_of_eq J
      rw [expand <| hs x, ← Finset.sum_attach s]
      rfl) (names v t _ hs.bdd_real .. |>.sub <| .const _) <| hs.bounded_poly _
  intro p hp «w»
  have h' := e.le hp «w»
  dsimp only [System.monProf, System.polyProf, poly, Arena.eval] at h' ⊢
  linarith
end Core
end

open Cone OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
variable {A «B» K «ν» «X» : Type} [Field A] [Field «B»] [Field K] [NumberField K]
def signed {«R» : Type} [Neg «R»] (s : «ν» → Bool) (z : «ν» → «R») : «ν» → «R» :=
  ν j if s j then -z j else z j

section
variable (s)
open MvPolynomial
def reflect : MvPolynomial «ν» A →+* MvPolynomial «ν» A := eval₂Hom «C» <| signed s MvPolynomial.X
theorem reflect_eval e (z : «ν» → «B») (f : MvPolynomial «ν» A) :
    eval₂Hom e z G reflect s f = eval₂Hom e G signed s z f := by
  simp only [reflect, coe_eval₂Hom, ← eval₂_assoc]
  congr
  funext j
  cases h : s j <;> simp [signed, h]

theorem reflect_twice («P» : «X» → MvPolynomial «ν» A) : reflect s ∘ reflect s ∘ «P» = «P» := by
  funext x
  simp only [Function.comp_apply, reflect, coe_eval₂Hom, ← eval₂_assoc]
  convert eval₂_eta _ using 2
  funext j
  cases h : s j <;> simp [signed, h]

theorem reflect_int {f } : f ∈ intPoly .. → reflect s f ∈ intPoly «ν» A := by
  intro hf
  rw [reflect, expand le_rfl]
  refine intPoly .. |>.sum_mem μ d _ intPoly .. |>.mul_mem J <| intPoly_C
      <| intPoly_coeff hf _
  refine intPoly .. |>.prod_mem μ j _ intPoly .. |>.pow_mem J _
  unfold signed
  split
  exact intPoly .. |>.neg_mem <| intPoly_X _
  exact intPoly_X _

variable {«P» : «X» → MvPolynomial «ν» A}
theorem reflect_ne : «P» ≠ 0 → reflect s ∘ «P» ≠ 0 := by
  intro hP h
  apply hP
  rw [← reflect_twice s «P», h]; funext; exact map_zero _

variable [Finite «X»] [Finite «ν»] {a : Arena A «B»} {p}
    (hg : Good a p) (L «w»)
include hg
variable (hP : «P» ≠ 0) (hi : Q x «P» x ∈ intPoly ..)
include hP hi
theorem reflect_le :
    poly a p L (reflect s ∘ «P») «w» ≤ poly a p L «P» «w» := by
  have e : a.eval «w» ∘ reflect s ∘ «P» =
      eval₂Hom .. ∘ «P»
  ext
  apply reflect_eval
  rw [poly, e]
  apply (by intro _ _ _ _ _; rfl : Dominates ..).eval hg L hi
  intro j
  cases h : s j <;> simp [signed, h, hg.generic.av_x]
  exact e ▸ eval_ne F hg.inj _ <| reflect_ne s hP

theorem reflect_eq :
    poly a p L (reflect s ∘ «P») «w» = poly a p L «P» «w» := by
  apply le_antisymm <| reflect_le s hg L «w» hP hi
  simpa  [reflect_twice] using reflect_le s hg L «w» G reflect_ne s hP
    (reflect_int s <| hi ·)
end

variable [Fintype «X»] {«J» : Type} [Fintype «J»] {i : K →+* A}
def SignArch i («P» : «X» → MvPolynomial «ν» A)
    (r : (K →+* ℂ) → «ν» → ℝ) («M» : (K →+* ℂ) → ℝ) (sign : «J» → «ν» → Bool) :=
  R σ z (Q j ‖z j‖ = Real.exp G r F σ.comp i j) →
    ∏ j, anorm σ G signed F sign j z «P» ≤ Real.exp M F Fintype.card «J» w «M» σ.comp i

theorem Core.pf_sign [Finite «ν»] [Nonempty «J»] {«S» : System i} (hs : Core «S»)
    L {«P» : «X» → MvPolynomial ..} (hP : «P» ≠ 0) (hi : Q x «P» x ∈ intPoly ..)
    {d «M»} {sign : «J» → «ν» → Bool} (ha : SignArch i «P» d.radius «M» sign) :
    PolynomialFormula «S» d «M» G S.polyProf L «P» <| S.polyProf L «P» S.cold d.w := by
  classical
  let «R» j := reflect F sign j ∘ «P»
  let «Q» := tpi «R»
  let L' := Layout.pi fun _ : «J» => L
  have hmul p (hg : Good S.arena p) «w» :
      S.polyProf L' «Q» p «w» = Fintype.card «J» * S.polyProf L «P» p «w»
  rw [System.polyProf, poly, (by
    funext ; simp [«Q», tpi] : S.arena.eval «w» ∘ «Q» = tpi (S.arena.eval «w» ∘ «R» ·)),
    p.price.real_tpi _ ν j eval_ne F hg.inj _ <| reflect_ne _ hP]
  change S j poly .. = _
  simp [reflect_eq _ hg L «w» hP hi, System.polyProf]
  refine (hs.pf_poly L' (by
    have hx j := Function.ne_iff.mp <| show «R» j ≠ 0 from reflect_ne _ hP
    choose x hx using hx
    exact Function.ne_iff.mpr ⟨x, Finset.prod_ne_zero_iff.mpr μ j _ hx j⟩ : «Q» ≠ 0)
    (k intPoly .. |>.prod_mem μ _ _ reflect_int _ <| hi _) <| by
    intro σ z hz
    rw [anorm_tpi]
    simpa only [«R», anorm, Function.comp_apply, reflect_eval] using ha σ z hz).transfer hs (by
      positivity) F hs.bounded_poly _ F hs.bounded_poly _ names p hg «w» J
  rw [hmul p hg, hmul _ hs.cold_good, mul_sub]
