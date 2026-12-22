module -- Revised for ShortFLT9, adapted from OpenAI.

public import OAI.NumberTheory.Beal.Gauss.Mirror

import OAI.NumberTheory.Beal.Cone.Costs
import OAI.NumberTheory.Beal.Cone.Ordinary

@[expose] public noncomputable section

/-!
## Tensor presentations of trials and batches

Place tap labels alongside tensor products of trial coefficients; the total
over assignments is the polynomial tensor used at a finite rear stage.
For batches take products first and sum only over prescribed assignment words.
-/

namespace OAI.NumberTheory.Beal.Gauss.Trial

open Cone OAI.NumberTheory.ExtendedRiemannHypothesis

variable {A B ν X : Type} [Field A] [Field B]
    (T : Trial A ν X)

abbrev gears : Fam (MvPolynomial ν A) X := Fam.tpi (fun s => .atom (T.site s) (T.coeff s))

theorem gears_unit : ∃ k, ∀ x, T.gears.coeff x k = 1 := by
  choose k hk using T.unit
  exact ⟨k, fun x => Finset.prod_eq_one (fun s _ => hk s x)⟩

variable [Finite X] (R : Rows X) (r : ℝ)

def listen : View Plane X := T.tap ⊔ R.backs r

omit [Finite X] in
theorem listen_sep : (T.listen R r).Separates := fun _ _ h =>
  T.sep _ _ fun a => (h a).1

def tape : Fam (MvPolynomial ν A) X := (Fam.view _ (T.listen R r)).tmul T.gears

variable {n : ℕ}

def batchTape (s : Finset (Fin n → X)) := (T.tape R r).batch s

theorem tape_ne [Nonempty X] : (T.tape R r).total ≠ 0 := by
  refine T.gears_unit.elim fun k hk => ?_
  let x : X := Classical.ofNonempty
  unfold tape
  refine Function.ne_iff.mpr ⟨((T.listen R r).encode x, k), ?_⟩
  rw [Fam.total_view_tmul_encode _ (T.listen_sep R r), hk]
  exact one_ne_zero

theorem batchTape_ne {s : Finset (Fin n → X)} (hs : s.Nonempty) :
    (T.batchTape R r s).total ≠ 0 := by
  obtain ⟨w,hw⟩ := hs
  refine T.gears_unit.elim fun k hk => ?_
  unfold batchTape tape
  refine Function.ne_iff.mpr ⟨(fun i => ((T.listen R r).encode (w i), k)), ?_⟩
  rw [Fam.total_batch_encode _ (T.listen_sep R r) w hw (fun _ => k)]
  rw [Finset.prod_eq_one (fun i _ => hk (w i))]
  exact one_ne_zero

theorem tape_coeff_int (x : X) (i) : (T.tape R r).coeff x i ∈ intPoly ν A := by
  refine (intPoly ν A).mul_mem ?_ ((intPoly ν A).prod_mem (fun s _ => T.integral s _ _))
  simp only [Fam.view, Fam.basis]
  split
  · exact (intPoly ν A).one_mem
  · exact (intPoly ν A).zero_mem

theorem tape_int (i) : (T.tape R r).total i ∈ intPoly ν A := by
  let := Fintype.ofFinite X
  rw [Fam.total_apply]
  exact (intPoly ν A).sum_mem fun _ _ => T.tape_coeff_int ..

theorem batchTape_int (s : Finset (Fin n → X)) (i) : (T.batchTape R r s).total i ∈ intPoly ν A := by
  rw [Fam.total_apply]
  refine (intPoly ν A).sum_mem fun w _ => ?_
  change ∏ j, (T.tape R r).coeff (w.val j) (i j) ∈ _
  exact (intPoly ν A).prod_mem fun _ _ => T.tape_coeff_int ..

variable [Finite ν] (a : Arena A B) (p : PriceAt B) (w : ν → ℝ)

omit [Finite X] in
theorem gears_gen : (∑ s, (T.leg a p w s).atSite (T.site s)).Gen (T.gears.mapCoeff (a.eval w)) := by
  refine (Body.gen_sum fun s => (T.gen_leg a p w s).atSite (T.site s)).reindex
    (Equiv.refl _) (fun _ _ _ => Iff.rfl) ?_
  simp

theorem tape_gen : ((T.body a p w).backed R r).Gen
    ((Fam.view _ (T.listen R r)).tmul (T.gears.mapCoeff (a.eval w))) := by
  rw [Body.backed, body, add_right_comm, ← Body.view_sup]
  exact (Body.view_gen _ _).add (T.gears_gen ..)

theorem tape_ord :
    ((T.body a p w).backed R r).ord =
    poly a p (T.tape R r).lay (T.tape R r).total w := by
  rw [Costs.ord_eq (T.tape_gen ..)]
  exact congrArg (p.price.real (T.tape R r).lay)
    (funext fun _ => Fam.total_view_tmul_map T.gears (a.eval w) _)

theorem batchTape_ord (s : Finset (Fin n → X)) :
    (((T.body a p w).backed R r).batch s).ord =
    poly a p (T.batchTape R r s).lay (T.batchTape R r s).total w := by
  rw [Costs.ord_eq ((T.tape_gen ..).batch s)]
  exact congrArg (p.price.real (T.batchTape R r s).lay)
    (funext fun _ => Fam.total_batch_map T.gears (a.eval w) s _)

end OAI.NumberTheory.Beal.Gauss.Trial
end

public noncomputable section

namespace OAI.NumberTheory.Beal.Gauss.Trial

open Cone
open scoped BigOperators

variable {A K ν X : Type} [Field A] [Field K] {T : Trial A ν X}
    {i : K →+* A} {n : ℕ} {s : Finset (Fin n → X)}
    [Fintype X] [Nonempty X]

private theorem dim_card (T : Trial A ν X) [∀ j, Fintype (T.idx j)] [DecidableEq T.S] :
    (Fintype.card (s × (Fin n → ∀ j, T.idx j)) : ℝ) ≤ Real.exp (n * T.dim) := by
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_pi, Fintype.card_fin,
    dim, Real.exp_nat_mul, Real.exp_add, mul_pow, Real.exp_sum]
  simp_rw [Nat.card_eq_fintype_card]
  have h (j) : 0 < (Fintype.card (T.idx j) : ℝ) := by positivity
  rw [Real.exp_log (by positivity)]
  simp_rw [Real.exp_log (h _)]
  have hs : Fintype.card s ≤ Fintype.card X ^ n := by
    simpa using Fintype.card_subtype_le (fun x => x ∈ s)
  exact_mod_cast Nat.mul_le_mul_right _ hs

@[expose] def Typical (s : Finset (Fin n → X)) (ε : ℝ) :=
  ∀ w ∈ s, ∀ f : X → ℝ, (∀ x, 0 ≤ f x) →
    ∑ j, f (w j) ≤ n * (1+ε) * ((∑ x, f x) / Nat.card X)

private theorem batch_bound (R : Rows X) (r : ℝ) [Fintype (T.batchTape R r s).idx]
    (σ : A →+* ℂ) (z : ν → ℂ) {ε : ℝ} (hs : Typical s ε)
    (b : X → ℝ) (hb : ∀ x k,
      ‖MvPolynomial.eval₂Hom σ z (T.gears.coeff x k)‖ ≤ Real.exp (b x)) :
    anorm σ z (T.batchTape R r s).total ≤
      Real.exp (n * T.dim + n * (1+ε) * 𝔼 x, b x) := by
  classical
  let (j : T.S) := Fintype.ofFinite (T.idx j)
  refine T.gears_unit.elim fun k hk => ?_
  have hb0 (x) : 0 ≤ b x := by
    have h := hb x k
    rwa [hk, map_one, norm_one, Real.one_le_exp_iff] at h
  let enc (p : s × (Fin n → ∀ j, T.idx j)) : (T.batchTape R r s).idx :=
    fun j => ((T.listen R r).encode (p.1.val j), p.2 j)
  let D := Finset.univ.image enc
  have outside (a) (_ : a ∈ Finset.univ) (ha : a ∉ D) :
      ‖MvPolynomial.eval₂Hom σ z ((T.batchTape R r s).total a)‖ = 0 := by
    suffices (T.batchTape R r s).total a = 0 by rw [this, map_zero, norm_zero]
    by_contra h
    refine (Fam.total_batch_ne (V := T.listen R r) T.gears a h).elim fun w hw' => ?_
    have hw := hw'.1
    have he := hw'.2
    exact ha (Finset.mem_image.mpr ⟨(⟨w,hw⟩,fun j => (a j).2),Finset.mem_univ _,
      funext fun j => Prod.ext (he j) rfl⟩)
  rw [anorm, ← Finset.sum_subset (Finset.subset_univ D) outside, Real.exp_add]
  apply le_trans _ (mul_le_mul_of_nonneg_right (show (D.card : ℝ) ≤ Real.exp (n*T.dim) from
    le_trans (by exact_mod_cast Finset.card_image_le) (dim_card (s := s) T))
    (Real.exp_pos _).le)
  rw [← nsmul_eq_mul]
  apply Finset.sum_le_card_nsmul
  refine Finset.forall_mem_image.mpr fun u _ => ?_
  let w := u.1.val
  have hw := u.1.property
  let q := u.2
  have e : (T.batchTape R r s).total (enc u) = ∏ j, T.gears.coeff (w j) (q j) :=
    Fam.total_batch_encode T.gears (T.listen_sep R r) w hw q
  rw [e, map_prod, norm_prod]
  apply (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun j _ => hb (w j) (q j))).trans
  rw [← Real.exp_sum, Real.exp_le_exp, Finset.expect_eq_sum_div_card,
    Finset.card_univ, ← Nat.card_eq_fintype_card]
  exact hs w hw b hb0

theorem Arch.batch (R : Rows X) (r : ℝ) [Fintype (T.batchTape R r s).idx]
    {J : Type} [Fintype J] {sign : J → ν → Bool} {ρ M}
    (h : T.Arch i ρ M sign) {ε : ℝ} (hε : 0 < ε) (hs : Typical s ε) :
    SignArch i (T.batchTape R r s).total ρ
      (fun σ => n * ((1+ε) * M σ + T.dim)) sign := by
  intro σ z hz
  refine (h σ z hz).elim fun b h' => ?_
  have hb := h'.1
  have hm := h'.2
  have hk (j : J) (x) (k) :
      ‖MvPolynomial.eval₂Hom σ (signed (sign j) z) (T.gears.coeff x k)‖ ≤ Real.exp (b j x) := by
    change ‖MvPolynomial.eval₂Hom σ _ (∏ l, T.coeff l (k l) x)‖ ≤ _
    rw [map_prod, norm_prod]
    exact hb j x k
  apply (Finset.prod_le_prod₀ (fun _ _ => anorm_nonneg ..)
    (fun j _ => batch_bound R r _ _ hs (b j) (hk j))).trans
  rw [← Real.exp_sum, Real.exp_le_exp, Finset.sum_add_distrib, Finset.sum_const,
    nsmul_eq_mul, ← Finset.mul_sum, ← Finset.card_mul_expect, Finset.card_univ]
  rw [mul_left_comm ((n:ℝ) * (1 + ε)), ← mul_add, add_comm, mul_assoc, ← mul_add]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left hm (add_nonneg zero_le_one hε.le)) le_rfl)
    (Nat.cast_nonneg n)) (Nat.cast_nonneg _)

end OAI.NumberTheory.Beal.Gauss.Trial
end

@[expose] public noncomputable section

/-!
## Stages of the trials

Dominance, homogeneity and convergence in mean.
-/

namespace OAI.NumberTheory.Beal.Gauss

open Cone Filter Topology

variable {A B K ν X : Type} [Field A] [Field B] [Field K] [NumberField K]
    {i : K →+* A} [Finite ν] [Finite X] (T : Trial A ν X)

def Trial.stage (a : Arena A B) (R : Rows X) (r : ℝ) (p : PriceAt B) (w : ν → ℝ) :=
  ((T.body a p w).backed R r).ord - r * R.base

variable [Costs] [Nonempty X]

theorem Trial.tendsto_stage (a : Arena A B) {R : Rows X} (hR : T.env = R.env)
    (p : PriceAt B) (w : ν → ℝ) :
    Tendsto (fun r => T.stage a R r p w) atTop (𝓝 (T.price a p w)) := by
  rw [price, hR]
  exact Costs.tendsto_cost R (T.body_sep ..)

theorem Dominates.price_le {a b : Arena A B} {p q : PriceAt B} (h : Dominates a p b q)
    (hp : Good a p) (hq : Good b q) (w : ν → ℝ) : T.price b q w ≤ T.price a p w := by
  obtain ⟨R,hR⟩ := T.env.rows_exists
  refine le_of_tendsto_of_tendsto' (T.tendsto_stage _ hR.symm ..)
    (T.tendsto_stage _ hR.symm ..) fun r => ?_
  rw [Trial.stage, Trial.stage, T.tape_ord, T.tape_ord]
  exact sub_le_sub_right (h.poly_le hp hq _ (T.tape_ne R r) (T.tape_int R r) _) _

namespace Core
variable {S : System i} (hs : Core S)
include hs

theorem cold_hom (w : ν → ℝ) {g : ℝ} (hg : 0 < g) :
    S.coldPrice (T.scale g) (g • w) = g * S.coldPrice T w := by
  have hd : Dominates S.arena S.cold (S.arena.scale g) (S.cold.scale hg) := by
    intro _ _ L T hi
    exact (hs.hom L hi hg).le
  have hd' : Dominates (S.arena.scale g) (S.cold.scale hg) S.arena S.cold := by
    intro _ _ L T hi
    exact (hs.hom L hi hg).ge
  unfold System.coldPrice
  rw [le_antisymm (hd'.price_le T (hs.cold_good.scale hg) hs.cold_good w)
    (hd.price_le T hs.cold_good (hs.cold_good.scale hg) w)]
  rw [Trial.price_scale, mul_inv_cancel_left₀ hg.ne']

theorem price_le (w : ν → ℝ) {v t} (s : S.Ω v t) : T.price S.arena (S.lab s) w ≤ S.coldPrice T w :=
  Dominates.price_le T (hs.dom s) hs.cold_good (hs.good s) w

theorem bounded_price : Bounded S (T.price S.arena) := fun _ _ w =>
  Mean.Bdd.of_interval (fun s =>
    (neg_le_neg (hs.price_le (T.scale (-1)) w s)).trans (T.mirror ..)) (hs.price_le T w)

omit [Costs] [Nonempty X] in
theorem bounded_stage (R : Rows X) (r : ℝ) : Bounded S (T.stage S.arena R r) := by
  intro v t w
  simp only [Trial.stage, T.tape_ord]
  exact (hs.bdd_real _ _ _ _).sub (.const _)

theorem tendsto_stage {R : Rows X} (hR : T.env = R.env) (w : ν → ℝ) (v t) :
    Tendsto (fun r => S.mean v t (fun s => T.stage S.arena R r (S.lab s) w))
      atTop (𝓝 (S.mean v t (fun s => T.price S.arena (S.lab s) w))) := by
  obtain ⟨_,_,hr,hc⟩ := hs.regular v t
  refine hr _ ?_ ?_ _ (hs.bounded_price T v t w) (fun _ => T.tendsto_stage _ hR _ _)
  · intro r
    simp only [Trial.stage, T.tape_ord]
    exact (hc _ _).sub continuous_const
  · exact fun _ _ h _ => Costs.stage_antitone R (T.body_sep ..) h

end Core

end OAI.NumberTheory.Beal.Gauss
