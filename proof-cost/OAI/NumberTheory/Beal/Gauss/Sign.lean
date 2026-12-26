module -- Revised for ShortFLT9, adapted from OpenAI.

public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
public import OAI.NumberTheory.Beal.Gauss.Core
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.FlexTopology
import OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Support
import OAI.Arithmetic

public noncomputable section

/-! Polynomials with integral coefficients. -/

namespace OAI.NumberTheory.Beal.Gauss

section

open MvPolynomial

def intPoly (ν A : Type) [Field A] : Subring (MvPolynomial ν A) :=
  (map (integralClosure ℤ A).toSubring.subtype).range

variable {ν A : Type} [Field A]

theorem intPoly_coeff {f : MvPolynomial ν A} (hf : f ∈ intPoly ν A) (d : ν →₀ ℕ) :
    IsIntegral ℤ (f.coeff d) := by
  obtain ⟨g, rfl⟩ := hf
  exact (g.coeff d).2

theorem intPoly_C {x : A} (hx : IsIntegral ℤ x) : C x ∈ intPoly ν A := ⟨C ⟨x,hx⟩, map_C _ _⟩

theorem intPoly_X (j : ν) : X j ∈ intPoly ν A := ⟨X j, map_X _ _⟩

end

/-! Power and limit conveniences for price arguments. -/

open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor Filter
open Topology

section
variable {S K X : Type} [Field K] [Finite X] {v : AbsoluteValue K ℝ}
variable (p : FlexPrice S v) (L : Layout S X) {T : X → K}

theorem real_tpow (hT : T ≠ 0) (n : ℕ) : p.real (L.pow n) (tpow T n) = n * p.real L T := by
  simp [tpow, Layout.pow, p.real_tpi _ (fun _ => hT)]

theorem real_smul {c : K} (hc : c ≠ 0) (hT : T ≠ 0) :
    p.real L (c • T) = Real.log (v c) + p.real L T := by
  have h := p.val_smul L c T
  rwa [p.val_eq_real _ (smul_ne_zero hc hT), p.val_eq_real _ hT,
    logBot, ite_eq_right (v.eq_zero.not.mpr hc), ← WithBot.coe_add, WithBot.coe_eq_coe] at h

end

theorem tendsto_log_linear (d : ℝ) (h : 0 ≤ d) :
    Tendsto (fun n : ℕ => Real.log (n*d + 1) / n) atTop (𝓝 0) := by
  rcases h.eq_or_lt with h | h
  · subst d; simp
  have hd : Tendsto (fun n : ℕ => n*d + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _
      (tendsto_natCast_atTop_atTop.atTop_mul_const h)
  simpa only [Function.comp_def, pow_one, mul_add, mul_one, add_neg_cancel_right,
      mul_comm _ d, inv_mul_cancel_left₀ h.ne'] using
    (Real.tendsto_pow_log_div_mul_add_atTop d⁻¹ (-d⁻¹) 1 (inv_ne_zero h.ne')).comp hd

/-- Regularization: an inequality up to sublinear (here logarithmic) error. -/
theorem le_of_power {a b d : ℝ} (hd : 0 ≤ d) (c : ℝ)
    (h : ∀ n : ℕ, 0 < n → n * a ≤ n * b + c * Real.log (n*d + 1)) : a ≤ b := by
  have h' := tendsto_const_nhds (x := b) |>.add ((tendsto_log_linear d hd).const_mul c)
  rw [mul_zero, add_zero] at h'
  apply ge_of_tendsto h'
  refine (eventually_gt_atTop 0).mono fun n hn => ?_
  apply le_of_mul_le_mul_left _ (Nat.cast_pos (α := ℝ) |>.mpr hn)
  apply (h n hn).trans
  rw [mul_add, mul_left_comm (n:ℝ) c, mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)]

end OAI.NumberTheory.Beal.Gauss
end

@[expose] public noncomputable section

namespace OAI.NumberTheory.Beal.Gauss

section

open Cone OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor Filter
open Topology

variable {A B ν X : Type} [Field A] [Field B] [Finite ν] [Finite X]

/-- Polynomial tensor price. -/
def poly (a : Arena A B) (p : PriceAt B) (L : Layout Plane X)
    (P : X → MvPolynomial ν A) (w : ν → ℝ) := p.price.real L (a.eval w ∘ P)

variable {P : X → MvPolynomial ν A} {L : Layout Plane X}

/-- Witness: lower coefficient-price estimate at every good price. -/
structure PowerCoeff (L : Layout Plane X) (P : X → MvPolynomial ν A)
    (ε : ℝ) (n : ℕ) (d : ν →₀ ℕ) : Prop where
  pos : 0 < n
  ne : coeff (tpow P n) d ≠ 0
  le {B : Type} [Field B] {a : Arena A B} {p : PriceAt B} (hg : Good a p) (w) :
    p.price.real (L.pow n) (a.emb ∘ coeff (tpow P n) d) - wt d w ≤
      n * poly a p L P w + n * ε

omit [Finite ν] [Finite X] in
theorem int_coeff_pow (hi : ∀ x, P x ∈ intPoly ν A) (n : ℕ) (d : ν →₀ ℕ)
    (x : Fin n → X) : IsIntegral ℤ (coeff (tpow P n) d x) :=
  intPoly_coeff ((intPoly ν A).prod_mem fun _ _ => hi _) _

omit [Finite ν] [Finite X] in
private theorem eval_pow (f : MvPolynomial ν A →+* B) (n : ℕ) : f ∘ tpow P n = tpow (f ∘ P) n := by
  funext x; simp [tpow, tpi]

/-- Choose a power and a common support bound in a single step. -/
private theorem small_overhead (P : X → MvPolynomial ν A) {c ε : ℝ} (hc : 0 ≤ c) (hε : 0 < ε)
    {Q : Prop} (use : ∀ n : ℕ, 0 < n → ∀ D : Finset (ν →₀ ℕ),
      (∀ x, (tpow P n x).support ⊆ D) → c * Real.log D.card ≤ n * ε → Q) : Q := by
  classical
  let := Fintype.ofFinite X
  let := Fintype.ofFinite ν
  let m := Finset.univ.sup fun x => (P x).totalDegree
  let k : ℝ := Fintype.card ν
  have hl := (tendsto_log_linear m (by positivity)).const_mul (c*k)
  rw [mul_zero] at hl
  obtain ⟨n,hn,hl⟩ := ((eventually_gt_atTop (0:ℕ)).and (hl.eventually_le_const hε)).exists
  let D := Finset.univ.biUnion fun x => (tpow P n x).support
  refine use n hn D (fun x d hd => Finset.mem_biUnion.mpr ⟨x,Finset.mem_univ _,hd⟩) ?_
  rcases D.eq_empty_or_nonempty with hd | hd
  · rw [hd, Finset.card_empty, Nat.cast_zero, Real.log_zero, mul_zero]; positivity
  have hcard : D.card ≤ (n*m+1)^Fintype.card ν := by
    refine Finsupp.card_le_of_degree_le fun d hd => ?_
    obtain ⟨x,_,hx⟩ := Finset.mem_biUnion.mp hd
    calc
      _ ≤ (tpow P n x).totalDegree := MvPolynomial.le_totalDegree hx
      _ ≤ ∑ j, (P (x j)).totalDegree := MvPolynomial.totalDegree_finsetProd _ _
      _ ≤ ∑ _j : Fin n, m := Finset.sum_le_sum fun j _ =>
        Finset.le_sup (f := fun y => (P y).totalDegree) (Finset.mem_univ (x j))
      _ = _ := by simp
  rw [← mul_div_assoc, mul_assoc, div_le_iff₀' (by positivity)] at hl
  apply le_trans _ hl
  apply mul_le_mul_of_nonneg_left _ hc
  unfold k
  rw [← Real.log_pow]
  exact Real.log_le_log (by exact_mod_cast hd.card_pos) (by exact_mod_cast hcard)

theorem extract_eval (p : PriceAt B) (e : A →+* B) (z : ν → B)
    (w : ν → ℝ) (hz : ∀ j, p.av (z j) = Real.exp (-w j)) (L : Layout Plane X)
    (hne : MvPolynomial.eval₂Hom e z ∘ P ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ n d, PowerCoeff L P ε n d ∧
      n * p.price.real L (MvPolynomial.eval₂Hom e z ∘ P) ≤
      p.price.real (L.pow n) (e ∘ coeff (tpow P n) d) - wt d w + n * ε := by
  classical
  let s := insert 0 L.finite_supp.toFinset
  have hs : s.Nonempty := Finset.insert_nonempty ..
  have hL : L.supp ⊆ s := by simp [s]
  refine small_overhead P (p.price.width_nonneg _ hs) hε fun n hn D hD hsmall => ?_
  have hL' := (L.supp_pow n).trans hL
  have dec : MvPolynomial.eval₂Hom e z ∘ tpow P n =
      ∑ d : D, mon d.val z • (e ∘ coeff (tpow P n) d.val) := by
    funext x
    rw [Finset.sum_apply]
    exact expand (hD x) _ _
  rw [eval_pow] at dec
  have hnz := tpow_ne_zero hne n
  rw [dec] at hnz
  refine (p.price.exists_term_real hs hL' hnz).elim fun d witness => ?_
  have hne' := witness.1
  have h := witness.2
  have hd : e ∘ coeff (tpow P n) d.val ≠ 0 := fun h => hne' (by rw [h, smul_zero])
  have hz' : mon d.val z ≠ 0 := fun h => hne' (by rw [h, zero_smul])
  rw [← dec, real_tpow _ _ hne, real_smul _ _ hz' hd, Fintype.card_coe,
    mon_radius (f := p.av) (w := -w) hz, Real.log_exp, map_neg, ← sub_eq_neg_add] at h
  have hcoeff : coeff (tpow P n) d.val ≠ 0 := fun hh => hd (by rw [hh]; funext; exact map_zero _)
  refine ⟨n,d,⟨hn,hcoeff,?_⟩, h.trans (by gcongr)⟩
  have hP : P ≠ 0 := fun h => hne (by rw [h]; funext; exact map_zero _)
  intro B' _ a q hg w'
  have h' := hg.lower w' hs hL' hD hcoeff
  rw [eval_pow, real_tpow _ _ (eval_ne (hg.inj w') hP)] at h'
  exact h'.trans (add_le_add le_rfl hsmall)

variable {a b : Arena A B} {p q : PriceAt B}

theorem Dominates.eval (h : Dominates a p b q) (hg : Good a p) (L : Layout Plane X)
    (hi : ∀ x, P x ∈ intPoly ν A) (z : ν → B) (w : ν → ℝ) (hz : ∀ j, q.av (z j) = Real.exp (-w j))
    (hne : MvPolynomial.eval₂Hom b.emb z ∘ P ≠ 0) :
    q.price.real L (MvPolynomial.eval₂Hom b.emb z ∘ P) ≤ poly a p L P w := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  refine (extract_eval _ _ _ _ hz L hne (half_pos hε)).elim fun n terms => ?_
  refine terms.elim fun d term => ?_
  have e := term.1
  have h₁ := term.2
  apply le_of_mul_le_mul_left _ (Nat.cast_pos (α := ℝ) |>.mpr e.pos)
  have h₂ := sub_le_sub (h (L.pow n) (int_coeff_pow hi n d)) (le_refl (wt d w))
  refine h₁.trans ((add_le_add (h₂.trans (e.le hg w)) le_rfl).trans_eq ?_)
  rw [add_assoc, ← mul_add, add_halves, mul_add]

theorem Dominates.poly_le (h : Dominates a p b q) (hp : Good a p) (hq : Good b q)
    (L : Layout Plane X) (hP : P ≠ 0) (hi : ∀ x, P x ∈ intPoly ν A) (w : ν → ℝ) :
    poly b q L P w ≤ poly a p L P w :=
  h.eval hp L hi _ _ (hq.generic.av_x w) (eval_ne (hq.inj w) hP)

theorem Good.scale (h : Good a p) {g : ℝ} (hg : 0 < g) : Good (a.scale g) (p.scale hg) where
  inj w := h.inj _
  generic := h.generic.scale hg
  lower := by
    classical
    intro ν X _ _ w L s hs hL P D hD d hd
    have hm : (L.map (g • ·)).supp ⊆ (s.image (g • ·) : Set Plane) := by
      simpa only [Layout.supp_map, Finset.coe_image] using Set.image_mono hL
    have h' := h.lower (g • w) (hs.image _) hm hD hd
    rw [map_smul, smul_eq_mul, Flat.width_scale _ hg.le] at h'
    rw [PriceAt.scale_real, PriceAt.scale_real, Arena.scale_eval, Arena.scale_emb]
    apply le_of_mul_le_mul_left _ hg
    rwa [mul_sub, mul_inv_cancel_left₀ hg.ne', mul_add, mul_inv_cancel_left₀ hg.ne',
      ← mul_assoc]

end

section

open Cone OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor

variable {A K ν X : Type} [Field A] [Field K]
    {i : K →+* A}

private theorem pow_opp (m n : ℕ) (h : m ≠ n) : ∃ z : ℂ, ‖z‖ = 1 ∧ z ^ m = -(z ^ n) := by
  wlog h' : n < m generalizing m n
  · obtain ⟨z,hz,e⟩ := this n m h.symm ((le_of_not_gt h').lt_of_ne h)
    exact ⟨_,hz,by rw [e, neg_neg]⟩
  have hn : 0 < m - n := Nat.sub_pos_of_lt h'
  obtain ⟨z,e⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : ℂ) hn
  refine ⟨z, ?_, ?_⟩
  · apply (pow_left_inj₀ (norm_nonneg z) zero_le_one hn.ne').mp
    rw [← norm_pow, e]; simp
  · rw [← Nat.sub_add_cancel h'.le, pow_add, e, neg_one_mul]

private theorem mon_opp (d e : ν →₀ ℕ) (h : d ≠ e) :
    ∃ g : ν → ℂ, (∀ j, ‖g j‖ = 1) ∧ mon d g = -mon e g := by
  classical
  obtain ⟨j,hj⟩ := Finsupp.ne_iff.mp h
  obtain ⟨z,hz,p⟩ := pow_opp _ _ hj
  let g (x : ν) := if x = j then z else 1
  refine ⟨g, fun x => by unfold g; split <;> simp [hz], ?_⟩
  have val (m : ν →₀ ℕ) : mon m g = z ^ m j := by
    rw [mon, Finsupp.prod, Finset.prod_eq_single j]
    · simp [g]
    · intro x _ hx; simp [g, hx]
    · intro h; simp only [Finsupp.mem_support_iff, not_not] at h; simp [h]
  rw [val, val, p]

private theorem cauchy_aux [Fintype X] (r : ν → ℝ) (d : ν →₀ ℕ) (s : Finset (ν →₀ ℕ)) (hd : d ∈ s)
    (C : ℝ) (a : (ν →₀ ℕ) → X → ℂ)
    (h : ∀ z : ν → ℂ, (∀ j, ‖z j‖ = Real.exp (r j)) →
      ∑ x, ‖∑ e ∈ s, mon e z * a e x‖ ≤ C) :
    Real.exp (wt d r) * ∑ x, ‖a d x‖ ≤ C := by
  classical
  induction s using Finset.strongInductionOn generalizing a C with
  | _ s ih =>
  by_cases hs : ∃ e ∈ s, e ≠ d
  · obtain ⟨e,he,hed⟩ := hs
    obtain ⟨g,hg,hge⟩ := mon_opp _ _ hed
    let b (m : ν →₀ ℕ) (x : X) := (mon d g + mon m g) * a m x
    have ng : ‖mon d g‖ = 1 := by simp [mon, Finsupp.prod, norm_prod, hg]
    have nb (x) : ‖b d x‖ = 2 * ‖a d x‖ := by
      unfold b; rw [← two_mul, norm_mul, norm_mul, ng]; norm_num
    apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 2)
    rw [mul_left_comm 2, Finset.mul_sum]
    simp_rw [← nb]
    refine ih _ (Finset.erase_ssubset he) (Finset.mem_erase.mpr ⟨hed.symm,hd⟩) _ _ fun z hz => ?_
    have hz' (j) : ‖(g*z) j‖ = Real.exp (r j) := by simp [hg, hz]
    rw [two_mul]
    apply le_trans _ (add_le_add (h z hz) (h _ hz'))
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    have calc1 :
        ∑ m ∈ s.erase e, mon m z * b m x =
          mon d g * ∑ m ∈ s, mon m z * a m x + ∑ m ∈ s, mon m (g*z) * a m x := by
      rw [Finset.sum_erase_eq_sub he, show b e x = 0 by simp [b, hge], mul_zero, sub_zero,
        Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      dsimp only [b]
      rw [mon_mul, ← mul_assoc, mul_add, add_mul, mul_comm (mon m z), mul_comm (mon m z),
        mul_assoc]
    simpa [calc1] using (norm_add_le _ _).trans_eq (by rw [norm_mul, ng, one_mul])
  · push Not at hs
    have : s = {d} := by ext; simp; exact ⟨hs _, by rintro rfl; exact hd⟩
    subst s
    let z : ν → ℂ := fun j => Real.exp (r j)
    have hz (j) : ‖z j‖ = Real.exp (r j) := by simp [z]
    have nz : ‖mon d z‖ = Real.exp (wt d r) := mon_radius (f := normHom) (x := z) hz d
    simpa [norm_mul, nz, Finset.mul_sum] using h z hz

variable [Fintype X]

def anorm (σ : A →+* ℂ) (z : ν → ℂ) (P : X → MvPolynomial ν A) :=
  ∑ x, ‖MvPolynomial.eval₂Hom σ z (P x)‖

theorem anorm_nonneg (σ : A →+* ℂ) (z : ν → ℂ) (P : X → MvPolynomial ν A) :
    0 ≤ anorm σ z P := Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem anorm_tpi {J : Type} [Fintype J] [DecidableEq J] (σ : A →+* ℂ)
    (z : ν → ℂ) (P : J → X → MvPolynomial ν A) : anorm σ z (tpi P) = ∏ j, anorm σ z (P j) := by
  simp [anorm, Fintype.prod_sum, tpi, norm_prod]

/-- Archimedean hypothesis on a polynomial tensor. -/
def PolyArch (i : K →+* A) (P : X → MvPolynomial ν A) (r : (K →+* ℂ) → ν → ℝ) (M : (K →+* ℂ) → ℝ) :=
  ∀ σ z, (∀ j, ‖z j‖ = Real.exp (r (σ.comp i) j)) →
    anorm σ z P ≤ Real.exp (M (σ.comp i))

variable {P : X → MvPolynomial ν A} {r : (K →+* ℂ) → ν → ℝ} {M : (K →+* ℂ) → ℝ}

theorem PolyArch.pow (h : PolyArch i P r M) (n : ℕ) :
    PolyArch i (tpow P n) r (fun σ => n * M σ) := by
  intro σ z hz
  simp only [tpow, anorm_tpi, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (anorm_nonneg ..) (h σ z hz) n

theorem PolyArch.cauchy (h : PolyArch i P r M) (d : ν →₀ ℕ) :
    Arch i (coeff P d) (fun σ => M σ - wt d (r σ)) := by
  classical
  intro σ
  rw [Real.exp_sub, le_div_iff₀' (Real.exp_pos _)]
  let s := insert d (Finset.univ.biUnion fun x => (P x).support)
  have hs (x) : (P x).support ⊆ s := fun _ hx => Finset.mem_insert_of_mem
    (Finset.mem_biUnion.mpr ⟨x,Finset.mem_univ _,hx⟩)
  apply cauchy_aux _ d s (Finset.mem_insert_self ..) _ (fun e x => σ (coeff P e x))
  intro z hz
  apply le_trans _ (h σ z hz)
  refine Finset.sum_le_sum fun x _ => le_of_eq ?_
  rw [expand (hs x), ← Finset.sum_attach s]
  rfl

end

section

open Cone OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Arith Filter Topology
open scoped BigOperators

structure Params (K ν : Type) [Field K] [NumberField K] where
  V : Finset (FinPlace K)
  t : ℝ
  ht : 0 < t
  w : ν → ℝ
  w₁ : (K →+* ℂ) → ν → ℝ
  w₂ : (K →+* ℂ) → ν → ℝ
  q : ℝ
  hq : 0 ≤ q

variable {K A ν : Type} [Field K] [NumberField K] [Field A]
  {i : K →+* A}

def Params.radius (d : Params K ν) (σ : K →+* ℂ) (j : ν) :=
  (d.w₁ σ j - d.w j + d.q * (d.w₂ σ j - d.w j)) / d.t

abbrev Profile (S : System i) (ν : Type) := PriceAt S.B → (ν → ℝ) → ℝ

/-- product formula inequality anchored at `c` (typically the distinguished cold price).
The profile `f` specifies prices at different weights. -/
def PolynomialFormula (S : System i) (d : Params K ν)
    (M : (K →+* ℂ) → ℝ) (f : Profile S ν) (c : ℝ) : Prop :=
  ∑ v ∈ d.V, v.place.weight * S.mean v d.t (fun s => c - f (S.lab s) d.w) ≤
    𝔼 σ, (d.t * M σ + (f S.cold (d.w₁ σ) - c) + d.q * (f S.cold (d.w₂ σ) - c))

variable {S : System i} {d : Params K ν} {M : (K →+* ℂ) → ℝ}
variable {f g : Profile S ν} {c b : ℝ}

def Bounded (S : System i) (f : Profile S ν) := ∀ v t w, Mean.Bdd (fun s : S.Ω v t => f (S.lab s) w)

theorem PolynomialFormula.transfer (hs : Core S) {n : ℝ} (hn : 0 < n)
    (h : PolynomialFormula S d (fun σ => n * M σ) g b) (hg : Bounded S g) (hf : Bounded S f)
    (hfg : ∀ (p : PriceAt S.B), Good S.arena p → ∀ w,
      g p w - b ≤ n * (f p w - c)) : PolynomialFormula S d M f c := by
  unfold PolynomialFormula at *
  apply le_of_mul_le_mul_left _ hn
  refine le_trans ?_ (h.trans ?_)
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ => ?_
    rw [mul_left_comm n, ← Mean.mul]
    apply mul_le_mul_of_nonneg_left _ v.place.weight_pos.le
    apply Mean.mono _ (((Mean.Bdd.const _).sub (hf _ _ _)).smul n)
      ((Mean.Bdd.const _).sub (hg _ _ _))
    intro s
    change n * (c - _) ≤ b - _
    rw [← neg_sub, mul_neg, ← neg_sub (g _ _), neg_le_neg_iff]
    exact hfg _ (hs.good s) _
  · rw [Finset.mul_expect]
    refine Finset.expect_le_expect fun σ _ => ?_
    rw [mul_add, mul_add, mul_left_comm n d.t, mul_left_comm n d.q]
    exact add_le_add (add_le_add le_rfl (hfg _ hs.cold_good _))
      (mul_le_mul_of_nonneg_left (hfg _ hs.cold_good _) d.hq)

theorem pf_limit {I : Type} (l : Filter I) [l.NeBot]
    (R : I → (K →+* ℂ) → ℝ) (F : I → Profile S ν) (C : I → ℝ)
    (hR : ∀ σ, Tendsto (fun j => R j σ) l (𝓝 (M σ)))
    (hF : ∀ w, Tendsto (fun j => F j S.cold w) l (𝓝 (f S.cold w)))
    (hv : ∀ v, Tendsto (fun j => S.mean v d.t (fun s => F j (S.lab s) d.w)) l
      (𝓝 (S.mean v d.t (fun s => f (S.lab s) d.w))))
    (hC : Tendsto C l (𝓝 c))
    (h : ∀ᶠ j in l, PolynomialFormula S d (R j) (F j) (C j)) : PolynomialFormula S d M f c := by
  simp only [PolynomialFormula, Mean.sub, Mean.const, Finset.expect] at *
  refine le_of_tendsto_of_tendsto ?_ ?_ h
  · exact tendsto_finsetSum _ fun v _ => (hC.sub (hv v)).const_mul _
  · exact (tendsto_finsetSum _ fun σ _ =>
      (((hR σ).const_mul _).add ((hF _).sub hC)).add (((hF _).sub hC).const_mul _)
      ).const_smul _

theorem pf_eps (R : ℝ → (K →+* ℂ) → ℝ) (hR : ∀ σ, Tendsto (fun ε => R ε σ) (𝓝[>] 0) (𝓝 (M σ)))
    (h : ∀ ε, 0 < ε → PolynomialFormula S d (R ε) f (c - ε)) : PolynomialFormula S d M f c := by
  refine pf_limit (𝓝[>] 0) R (fun _ => f) (fun ε => c - ε) hR
    (fun _ => tendsto_const_nhds) (fun _ => tendsto_const_nhds) ?_ ?_
  · have h0 : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using h0.const_sub c
  · exact eventually_nhdsWithin_of_forall h

namespace System

variable {X : Type} [Finite X]

def monProf (S : System i) (L : Layout Plane X) (T : X → A) (m : ν →₀ ℕ) : Profile S ν :=
  fun p w => p.price.real L (S.arena.emb ∘ T) - wt m w

def polyProf (S : System i) [Finite ν] (L : Layout Plane X)
    (P : X → MvPolynomial ν A) : Profile S ν := fun p => poly S.arena p L P

end System

namespace Core
variable (hs : Core S)
include hs

variable {X : Type} {T : X → A} (L : Layout Plane X) (m : ν →₀ ℕ)
    {P : X → MvPolynomial ν A}

theorem bdd_real [Finite X] (T : X → S.B) (v t) :
    Mean.Bdd (fun s : S.Ω v t => (S.lab s).price.real L T) := by
  obtain ⟨_,_,_,hc⟩ := hs.regular v t
  exact Mean.bdd_of_continuous (hc L T)

theorem bounded_mon [Finite X] : Bounded S (S.monProf L T m) :=
  fun v t _ => (hs.bdd_real L _ v t).sub (.const _)

theorem bounded_poly [Finite X] [Finite ν] : Bounded S (S.polyProf L P) :=
  fun v t _ => hs.bdd_real L _ v t

variable [Fintype X]

theorem pf_mon (hne : T ≠ 0) (hi : ∀ x, IsIntegral ℤ (T x))
    (ha : Arch i T (fun σ => M σ - wt m (d.radius σ))) :
    PolynomialFormula S d M (S.monProf L T m) (S.monProf L T m S.cold d.w) := by
  simp only [PolynomialFormula, System.monProf, sub_sub_sub_cancel_right]
  apply (hs.pf L hne hi ha _ d.ht).trans_eq
  rw [Finset.mul_expect]
  refine Finset.expect_congr rfl fun σ _ => ?_
  have hr : d.t • d.radius σ = d.w₁ σ - d.w + d.q • (d.w₂ σ - d.w) := by
    funext j; simp [Params.radius, mul_div_cancel₀ _ d.ht.ne']
  rw [mul_sub, ← smul_eq_mul d.t (wt m _), ← map_smul, hr,
    map_add, map_sub, map_smul, map_sub, smul_eq_mul]
  rw [sub_sub_sub_cancel_left, sub_sub_sub_cancel_left, sub_add_eq_sub_sub,
    sub_eq_add_neg _ (_ - _), neg_sub, sub_eq_add_neg _ (_ * _), ← mul_neg, neg_sub]

theorem pf_poly [Finite ν] (hne : P ≠ 0) (hi : ∀ x, P x ∈ intPoly ν A)
    (ha : PolyArch i P d.radius M) :
    PolynomialFormula S d M (S.polyProf L P) (S.polyProf L P S.cold d.w) := by
  apply pf_eps (fun _ => M) (fun _ => tendsto_const_nhds)
  intro ε hε
  obtain ⟨n,m,e,h⟩ := extract_eval _ _ _ _ (hs.cold_good.generic.av_x d.w) L
    (eval_ne (hs.cold_good.inj d.w) hne) (half_pos hε)
  refine PolynomialFormula.transfer hs (Nat.cast_pos.mpr e.pos)
    (hs.pf_mon (L.pow n) m e.ne (int_coeff_pow hi n m) ((ha.pow n).cauchy m))
    (hs.bounded_mon _ _) (hs.bounded_poly _) ?_
  intro p hp w
  have h' := e.le hp w
  dsimp only [System.monProf, System.polyProf, poly, Arena.eval] at h' ⊢
  refine (sub_le_sub h' (sub_le_iff_le_add.mpr h)).trans_eq ?_
  rw [sub_sub_eq_add_sub, add_assoc, ← mul_add, add_halves, mul_sub, mul_sub,
    sub_sub_eq_add_sub]

end Core

end

open Cone OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor

variable {A B K ν X : Type} [Field A] [Field B] [Field K] [NumberField K]

def signed {R : Type} [Neg R] (s : ν → Bool) (z : ν → R) : ν → R :=
  fun j => if s j then -z j else z j

section
variable (s : ν → Bool)
open MvPolynomial

private def reflect : MvPolynomial ν A →+* MvPolynomial ν A := eval₂Hom C (signed s MvPolynomial.X)

private theorem reflect_eval (e : A →+* B) (z : ν → B) (f : MvPolynomial ν A) :
    eval₂Hom e z (reflect s f) = eval₂Hom e (signed s z) f := by
  simp only [reflect, coe_eval₂Hom, ← eval₂_assoc]
  congr 1
  funext j
  cases h : s j <;> simp [signed, h]

private theorem reflect_twice (P : X → MvPolynomial ν A) : reflect s ∘ reflect s ∘ P = P := by
  funext x
  simp only [Function.comp_apply, reflect, coe_eval₂Hom, ← eval₂_assoc]
  convert eval₂_eta (P x) using 2
  funext j
  cases h : s j <;> simp [signed, h]

private theorem reflect_int {f : MvPolynomial ν A} (hf : f ∈ intPoly ν A) :
    reflect s f ∈ intPoly ν A := by
  rw [reflect, expand le_rfl]
  refine (intPoly ν A).sum_mem fun d _ => (intPoly ν A).mul_mem ?_ (intPoly_C (intPoly_coeff hf _))
  refine (intPoly ν A).prod_mem fun j _ => (intPoly ν A).pow_mem ?_ _
  unfold signed
  split
  · exact (intPoly ν A).neg_mem (intPoly_X _)
  · exact intPoly_X _

variable {P : X → MvPolynomial ν A}

private theorem reflect_ne (hP : P ≠ 0) : reflect s ∘ P ≠ 0 := by
  intro h
  exact hP (by rw [← reflect_twice s P, h]; funext; exact map_zero _)

variable [Finite X] [Finite ν] {a : Arena A B} {p : PriceAt B}
    (hg : Good a p) (L : Layout Plane X) (w : ν → ℝ)
include hg

private theorem reflect_le (hP : P ≠ 0) (hi : ∀ x, P x ∈ intPoly ν A) :
    poly a p L (reflect s ∘ P) w ≤ poly a p L P w := by
  have e : a.eval w ∘ reflect s ∘ P =
      eval₂Hom a.emb (signed s (a.x w)) ∘ P := funext fun _ => reflect_eval ..
  rw [poly, e]
  have hd : Dominates a p a p := by intro _ _ _ _ _; exact le_rfl
  apply hd.eval hg L hi
  · intro j
    cases h : s j <;> simp [signed, h, hg.generic.av_x]
  · rw [← e]; exact eval_ne (hg.inj _) (reflect_ne s hP)

private theorem reflect_eq (hP : P ≠ 0) (hi : ∀ x, P x ∈ intPoly ν A) :
    poly a p L (reflect s ∘ P) w = poly a p L P w := by
  apply le_antisymm (reflect_le s hg L w hP hi)
  simpa only [reflect_twice] using reflect_le s hg L w (reflect_ne s hP)
    (fun x => reflect_int s (hi x))
end

variable [Fintype X] {J : Type} [Fintype J] {i : K →+* A}

def SignArch (i : K →+* A) (P : X → MvPolynomial ν A)
    (r : (K →+* ℂ) → ν → ℝ) (M : (K →+* ℂ) → ℝ) (sign : J → ν → Bool) :=
  ∀ σ z, (∀ j, ‖z j‖ = Real.exp (r (σ.comp i) j)) →
    ∏ j, anorm σ (signed (sign j) z) P ≤ Real.exp (Fintype.card J * M (σ.comp i))

theorem Core.pf_sign [Finite ν] [Nonempty J] {S : System i} (hs : Core S)
    (L : Layout Plane X) {P : X → MvPolynomial ν A} (hP : P ≠ 0) (hi : ∀ x, P x ∈ intPoly ν A)
    {d : Params K ν} {M} {sign : J → ν → Bool} (ha : SignArch i P d.radius M sign) :
    PolynomialFormula S d M (S.polyProf L P) (S.polyProf L P S.cold d.w) := by
  classical
  let R (j) := reflect (sign j) ∘ P
  let Q := tpi R
  let L' := Layout.pi (fun _ : J => L)
  have harch : PolyArch i Q d.radius (fun σ => Fintype.card J * M σ) := by
    intro σ z hz
    unfold Q
    rw [anorm_tpi]
    simpa only [R, anorm, Function.comp_apply, reflect_eval] using ha σ z hz
  have hne : Q ≠ 0 := by
    have hx (j) := Function.ne_iff.mp (show R j ≠ 0 from reflect_ne _ hP)
    choose x hx using hx
    exact Function.ne_iff.mpr ⟨x, Finset.prod_ne_zero_iff.mpr fun j _ => hx j⟩
  have hmul (p) (hg : Good S.arena p) (w) :
      S.polyProf L' Q p w = Fintype.card J * S.polyProf L P p w := by
    have e : S.arena.eval w ∘ Q = tpi (fun j => S.arena.eval w ∘ R j) := by
      funext x; simp [Q, tpi]
    rw [System.polyProf, poly, e,
      p.price.real_tpi _ (fun j => eval_ne (hg.inj _) (reflect_ne (sign j) hP))]
    change ∑ j, poly S.arena p L (reflect (sign j) ∘ P) w = _
    simp [reflect_eq _ hg L w hP hi, System.polyProf]
  have hq := hs.pf_poly L' hne
    (fun _ => (intPoly ν A).prod_mem fun _ _ => reflect_int _ (hi _)) harch
  refine hq.transfer hs (by positivity) (hs.bounded_poly _) (hs.bounded_poly _) fun p hg w => ?_
  rw [hmul p hg, hmul _ hs.cold_good, mul_sub]

end OAI.NumberTheory.Beal.Gauss
