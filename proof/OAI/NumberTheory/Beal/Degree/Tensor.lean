module -- Revised for ShortFLT9, adapted from OpenAI.

public import OAI.NumberTheory.Beal.Cone.Convexity
public import OAI.NumberTheory.Beal.Degree.SingularValues

import OAI.NumberTheory.Beal.Cone.Ordinary
import OAI.NumberTheory.Beal.Gauss.Diagonal
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.FlexTopology
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Soft

@[expose] public noncomputable section

namespace OAI.NumberTheory.Beal.Degree

section

open Real Matrix

section hinge

variable {K n : Type} [Field K] [Fintype n] [DecidableEq n]
variable {v : AbsoluteValue K ℝ}
variable {A B : GL n K} {d e : n → Kˣ}

/--
The diagonal of a triangular representative is majorized (in log-price) by the
singular values. Replace low-price rows with diagonal rows at a price threshold
to witness the left-hand side as a determinant. After an isometric column
change the entries have column bounds giving the right-hand side.
-/
private theorem hinge_max (hv : IsNonarchimedean v) (hs : Sing v A d) (he : TDiag v A e) (u : Kˣ) :
    ∑ i, max (sp v (e i)) (sp v u) ≤ ∑ i, max (sp v (d i)) (sp v u) := by
  refine he.elim fun R hr => ?_
  have ir := hr.1
  have t := hr.2.1
  have td := hr.2.2
  let M : Matrix n n K := .of fun i j =>
    if sp v u ≤ sp v (e i) then (A*R) i j else if i=j then (u : K) else 0
  have mt : Tri M := by
    intro σ hn
    exact t σ fun j h he => hn j h (by simp only [M, of_apply, he, ite_eq_right h, ite_self])
  have md : v M.det = exp (∑ i, max (sp v (e i)) (sp v u)) := by
    rw [mt.det, map_prod, exp_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hi : sp v u ≤ sp v (e i)
    · simp only [M, of_apply, hi, ite_true, max_eq_left hi, td, exp_sp]
    · simp only [M, of_apply, hi, ite_false, ite_true, max_eq_right (le_of_not_ge hi), exp_sp]
  refine (hs.right hv ir).elim fun P hP => hP.elim fun Q factors => ?_
  have hp := factors.1
  have hq := factors.2.1
  have hA := factors.2.2
  rw [← exp_le_exp, ← md, exp_sum]
  have md' : v (M * (Q⁻¹).val).det = v M.det := by
    rw [det_mul, map_mul, ← exp_lcd, hq.inv.lcd_zero hv, exp_zero, mul_one]
  rw [← md']
  apply av_det_le v hv
  intro i j
  by_cases hi : sp v u ≤ sp v (e i)
  · have heq : (M * (Q⁻¹).val) i j = (P * dia d) i j := by
      rw [← mul_inv_cancel_right (P * dia d) Q, ← hA]
      simp only [Units.val_mul, Matrix.mul_apply, M, of_apply, ite_eq_left hi]
    rw [heq, mul_dia, map_mul]
    apply le_trans (mul_le_of_le_one_left (v.nonneg _) (hp.1 i j))
    simpa only [← exp_sp] using exp_le_exp.mpr (le_max_left ..)
  · have heq : (M * (Q⁻¹).val) i j = (u : K) * (Q⁻¹) i j := by
      simp [Matrix.mul_apply, M, hi, ite_mul]
    rw [heq, map_mul]
    apply le_trans (mul_le_of_le_one_right (v.nonneg _) (hq.2 i j))
    simpa only [← exp_sp] using exp_le_exp.mpr (le_max_right ..)

private def energy (v : AbsoluteValue K ℝ) (d : n → Kˣ) : ℝ :=
  ∑ j, ∑ i, 2 * max (sp v (d i)) (sp v (d j))

/-- Use each midpoint log singular value as a determinant threshold. The two
endpoints pay at least twice the midpoint maximum at every entry, with a
surplus equal to the absolute shift on the diagonal. -/
private theorem mid_energy (hv : IsNonarchimedean v)
    (hs : Sing v A d) (r m : n → Kˣ) (hr : Sing v (dia r * A) d)
    (hm : ∀ i, sp v (m i) = sp v (r i) / 2) (he : TDiag v (dia m * A) e) :
    energy v e + ∑ i, |sp v (m i)| ≤ energy v d := by
  let a := m⁻¹ * e
  let b := r * a
  have ha := he.left m⁻¹
  rw [map_inv, inv_mul_cancel_left] at ha
  let F (u : Kˣ) i := max (sp v (a i)) (sp v u) + max (sp v (b i)) (sp v u)
  have low u i : 2 * max (sp v (e i)) (sp v u) ≤ F u i ∧
      (u = e i → F u i = 2 * max (sp v (e i)) (sp v u) + |sp v (m i)|) := by
    -- At each threshold the two ends dominate twice the midpoint.
    -- At the midpoint itself their excess is the sum of the positive
    -- and negative parts of the displacement.
    have h : sp v (b i) = sp v (m i) + sp v (e i) := by
      change sp v (r i * ((m i)⁻¹ * e i)) = _
      rw [sp_mul, sp_mul, sp_inv, ← add_assoc, ← sub_eq_add_neg, hm, sub_half]
    unfold F
    rw [h, show sp v (a i) = -sp v (m i) + sp v (e i) by
      exact (sp_mul ..).trans (congrArg (· + _) (sp_inv ..))]
    constructor
    · rw [two_mul]
      rcases le_total (sp v u) (sp v (e i)) with hu|hu
      · rw [max_eq_left hu]
        refine le_trans ?_ (add_le_add (le_max_left _ _) (le_max_left _ _))
        rw [add_add_add_comm, neg_add_cancel, zero_add]
      · rw [max_eq_right hu]
        exact add_le_add (le_max_right _ _) (le_max_right _ _)
    · rintro rfl
      rw [max_self, two_mul, add_comm (-_), add_comm (sp v (m i))]
      have peel (x y : ℝ) : max (x + y) x = x + max y 0 := by
        rw [← max_add_add_left, add_zero]
      rw [peel, peel, add_add_add_comm, add_comm (max _ 0)]
      exact congrArg (_ + ·) (posPart_add_negPart _)
  have high u : ∑ i, F u i ≤ ∑ i, 2 * max (sp v (d i)) (sp v u) := by
    unfold F
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, two_mul]
    exact add_le_add (hinge_max hv hs ha u) (hinge_max hv hr (ha.left r) u)
  unfold energy
  calc
    _ ≤ ∑ j, ∑ i, F (e j) i := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [← le_sub_iff_add_le', ← Finset.sum_sub_distrib]
      apply le_trans _ (Finset.single_le_sum (fun i _ => sub_nonneg.mpr (low (e j) i).1)
        (Finset.mem_univ j))
      rw [(low (e j) j).2 rfl, add_sub_cancel_left]
    _ ≤ ∑ j, ∑ i, 2 * max (sp v (d i)) (sp v (e j)) := Finset.sum_le_sum fun j _ => high (e j)
    _ ≤ _ := by
      rw [Finset.sum_comm]
      exact Finset.sum_le_sum fun j _ =>
        le_trans (Finset.sum_le_sum fun i _ => by rw [max_comm]; exact (low (d j) i).1) (high (d j))

end hinge

section SAT

variable {J K : Type} [Fintype J] [Field K]
variable {D : J → Type} [∀ j, Fintype (D j)] [∀ j, DecidableEq (D j)]

/--
Sublevel sets of a matrix price. Left multiplication adds the sum
of entry bounds to the threshold. Row scalings preserve the sublevel
at the midpoint whenever both endpoints belong.
-/
structure MatrixPrice (v : AbsoluteValue K ℝ) (f : (∀ j, GL (D j) K) → ℝ → Prop) : Prop where
  left (A B : ∀ j, GL (D j) K) {t : ℝ} (b : J → ℝ) (hb : ∀ j, Size v (A j) (exp (b j))) :
    f B t → f (A*B) (t + ∑ j, b j)
  mid (A : ∀ j, GL (D j) K) {t : ℝ} (r m : ∀ j, D j → Kˣ)
      (hm : ∀ j i, sp v (m j i) = sp v (r j i) / 2) :
    f A t → f (fun j => dia (r j) * A j) t → f (fun j => dia (m j) * A j) t

variable {v : AbsoluteValue K ℝ} {f : (∀ j, GL (D j) K) → ℝ → Prop} {t : ℝ}

theorem MatrixPrice.iso (hf : MatrixPrice v f) (A B : ∀ j, GL (D j) K) (ha : ∀ j, Iso v (A j)) :
    f B t → f (A * B) t := by
  simpa using hf.left A B (t := t) (fun _ => 0) (fun j => exp_zero ▸ (ha j).1)

private def total (v : AbsoluteValue K ℝ) (d : ∀ j, D j → Kˣ) : ℝ := ∑ j, energy v (d j)

private theorem min_energy (hv : IsNonarchimedean v)
    (A : ∀ j, GL (D j) K) (hA : f A t) {δ : ℝ} (hδ : 0 < δ) :
    ∃ B d, f B t ∧ (∀ j, lcd v (B j) = lcd v (A j)) ∧
      (∀ j, Sing v (B j) (d j)) ∧
      ∀ C e, f C t → (∀ j, lcd v (C j) = lcd v (B j)) →
        (∀ j, Sing v (C j) (e j)) → total v d ≤ total v e + δ := by
  let S : Set ℝ := {x | ∃ B d, f B t ∧ (∀ j, lcd v (B j) = lcd v (A j)) ∧
    (∀ j, Sing v (B j) (d j)) ∧ x = total v d}
  have hn : S.Nonempty := by
    choose d hd using fun j => exists_sing hv (A j)
    exact ⟨total v d,A,d,hA,fun _ => rfl,hd,rfl⟩
  have hb : BddBelow S := by
    refine ⟨∑ j, ∑ _i : D j, 2 * lcd v (A j), ?_⟩
    rintro _ ⟨B, d, _, h, hs, rfl⟩
    refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => ?_
    rw [← h, ← (hs j).sum hv, Finset.mul_sum]
    exact Finset.sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left (le_max_left ..) zero_le_two
  obtain ⟨_,⟨B,d,hf,hl,hd,rfl⟩,h⟩ := exists_lt_of_csInf_lt hn (lt_add_of_pos_right _ hδ)
  refine ⟨B,d,hf,hl,hd,fun C e hc hl' he => ?_⟩
  have heS : total v e ∈ S := ⟨C,e,hc,fun j => (hl' j).trans (hl j),he,rfl⟩
  exact h.le.trans (add_le_add_left (csInf_le hb heS) _)

/-- There is a tuple B in the given price sublevel and with fixed determinant prices that
conjugates every allowed symmetry into the exp(2δ)-ball.
-/
private theorem near_center (hv : IsNonarchimedean v) (ho : Function.Surjective (sp v))
    (hf : MatrixPrice v f) (A : ∀ j, GL (D j) K) (hA : f A t) {δ : ℝ} (hδ : 0 < δ) :
    ∃ B, f B t ∧ (∀ j, lcd v (B j) = lcd v (A j)) ∧
      ∀ U, (∀ j, Iso v (U j)) → f (B * U) t →
      ∀ j, Size v (B j * U j * (B j)⁻¹) (exp (2 * δ)) := by
  -- Work throughout with one almost-minimizer, with directions d.
  refine (min_energy hv A hA hδ).elim fun B hB => hB.elim fun d best => ?_
  have hBA := best.1
  have hBl := best.2.1
  have hBd := best.2.2.1
  have hmin := best.2.2.2
  refine ⟨B,hBA,hBl,fun U hu hu' => ?_⟩
  choose r hr using fun j => exists_sing hv (B j * U j * (B j)⁻¹)
  choose P Q factors using fun j => hr j
  have hp j := (factors j).1
  have hq j := (factors j).2.1
  choose m hm using fun j i => ho (sp v (r j i) / 2)
  let C j := dia (m j) * (Q j * B j)
  have endpoint j : dia (r j) * (Q j * B j) = (P j)⁻¹ * (B j * U j) := by
    rw [eq_inv_mul_iff_mul_eq, ← mul_assoc, ← mul_assoc, ← (factors j).2.2, inv_mul_cancel_right]
  have hc : f C t := by
    refine hf.mid (Q*B) r m hm (hf.iso Q B hq hBA) ?_
    rw [show (fun j => dia (r j) * (Q*B) j) = P⁻¹ * (B*U) from funext endpoint]
    exact hf.iso P⁻¹ (B*U) (fun j => (hp j).inv) hu'
  have hcl j : lcd v (C j) = lcd v (B j) := by
    simp [C, lcd_mul, lcd_dia, hm, ← Finset.sum_div, (hr j).sum hv, lcd_inv,
      (hu j).lcd_zero hv, (hq j).lcd_zero hv]
  choose e he using fun j => exists_sing_tri hv (C j)
  let Dm j := ∑ i, |sp v (m j i)|
  have energy_ok : total v e + ∑ j, Dm j ≤ total v d := by
    rw [total, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    refine mid_energy hv ((hBd j).left hv (hq j)) (r j) (m j) ?_ (hm j) (he j).2
    simpa only [endpoint] using ((hBd j).right hv (hu j)).left hv (hp j).inv
  have cost := le_of_add_le_add_left (energy_ok.trans (hmin C e hc hcl (fun j => (he j).1)))
  intro j
  have cj : Dm j ≤ δ :=
    (Finset.single_le_sum (f := Dm)
      (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _)) (Finset.mem_univ j)).trans cost
  refine (hr j).size hv (fun i => ?_)
  rw [← div_le_iff₀' (by norm_num), ← hm j i]
  exact (le_abs_self _).trans ((Finset.single_le_sum (f := fun i => |sp v (m j i)|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ i)).trans cj)

/-- Quantitative span in dual form: a test on the given matrices controls
the test on every matrix unit. `loss` is a log-price additive loss. -/
def SpanTest {n Γ : Type} [Fintype n] [DecidableEq n] (v : AbsoluteValue K ℝ)
    (U : Γ → GL n K) (loss : ℝ) : Prop :=
  ∀ (x : n → n → K) (b : ℝ),
    (∀ g, v (∑ i, ∑ j, x i j * U g i j) ≤ exp b) →
    ∀ i j, v (x i j) ≤ exp (b + loss)

private theorem inv_of_span {n Γ : Type} [Fintype n] [DecidableEq n] [Nonempty n]
    (hv : IsNonarchimedean v) {U : Γ → GL n K} {loss : ℝ}
    (hs : SpanTest v U loss) (B : GL n K) (b : ℝ) (h : ∀ g, Size v (B * U g * B⁻¹) (exp b)) :
    Size v B⁻¹ (exp (b + loss - lcd v B / Fintype.card n)) := by
  obtain ⟨⟨j,i⟩,_,hm⟩ := Finset.exists_max_image Finset.univ
    (fun p : n × n => v (B p.1 p.2)) Finset.univ_nonempty
  have hbm : Size v B (v (B j i)) := fun j i => hm (j,i) (Finset.mem_univ _)
  have lb : exp (lcd v B / Fintype.card n) ≤ v (B j i) := by
    have hn : Fintype.card n ≠ 0 := Fintype.card_ne_zero
    apply le_of_pow_le_pow_left₀ hn (v.nonneg _)
    rw [← exp_nat_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn)]
    exact hbm.det_le hv
  intro k l
  rw [exp_sub, le_div_iff₀' (exp_pos _)]
  apply (mul_le_mul_of_nonneg_right lb (v.nonneg _)).trans
  rw [← map_mul]
  refine hs (fun i k => B j i * (B⁻¹) k l) b ?_ i k
  intro g
  refine le_trans (congrArg v ?_).le (h g j l)
  rw [mul_assoc]
  simp only [Units.val_mul, Matrix.mul_apply, Finset.mul_sum, mul_comm, mul_left_comm]

open Filter Topology

theorem det_bound [∀ j, Nonempty (D j)]
    (hv : IsNonarchimedean v) (ho : Function.Surjective (sp v)) (hf : MatrixPrice v f)
    {Γ : Type} (U : Γ → ∀ j, GL (D j) K)
    (hu : ∀ g j, Iso v (U g j)) (hi : ∀ B g, f B t → f (B * U g) t)
    (loss : J → ℝ) (hs : ∀ j, SpanTest v (fun g => U g j) (loss j))
    (A : ∀ j, GL (D j) K) (hA : f A t) {r : ℝ} (hr : ∀ x, f 1 x → r ≤ x) :
    r + ∑ j, (lcd v (A j) / Fintype.card (D j) - loss j) ≤ t := by
  let fees δ j := 2*δ + loss j - lcd v (A j) / Fintype.card (D j)
  let bound δ := t + ∑ j, fees δ j
  have ct : Continuous bound := by unfold bound fees; fun_prop
  have pos (δ : ℝ) (hδ : 0 < δ) : r ≤ bound δ := by
    refine (near_center hv ho hf A hA hδ).elim fun B center => ?_
    have hBA := center.1
    have hBl := center.2.1
    have hconj := center.2.2
    apply hr
    rw [← inv_mul_cancel B]
    refine hf.left _ _ (fees δ) ?_ hBA
    intro j
    unfold fees
    rw [← hBl]
    apply inv_of_span hv (hs j)
    exact fun g => hconj _ (hu g) (hi B g hBA) j
  have clim : Tendsto bound (𝓝[>] 0) (𝓝 (bound 0)) :=
    (ct.tendsto 0).mono_left nhdsWithin_le_nhds
  have atZero : r ≤ bound 0 := ge_of_tendsto clim (eventually_nhdsWithin_of_forall pos)
  rw [← le_sub_iff_add_le, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  simpa only [bound, fees, mul_zero, zero_add, neg_sub] using atZero

end SAT

end

open Cone Real Matrix OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor

structure Stage (L : PriceModel) (X J : Type) where
  c : Fam L.K X
  h : J → Plane

variable {L : PriceModel} {X J : Type} {D E : J → Type}

abbrev Lines (L : PriceModel) (X : Type) {J : Type} (D : J → Type) := ∀ j, X → D j → L.K

def Lines.act [∀ j, Fintype (D j)] [∀ j, DecidableEq (D j)]
    (f : Lines L X D) (A : ∀ j, GL (D j) L.K) : Lines L X D := fun j x => (A j).val *ᵥ f j x

section
variable [∀ j, Fintype (D j)] [∀ j, DecidableEq (D j)] (f : Lines L X D)

@[simp] theorem Lines.act_one : f.act 1 = f := by funext j x; simp [act]

theorem Lines.act_mul (A B : ∀ j, GL (D j) L.K) : f.act (A*B) = (f.act B).act A := by
  funext j x
  simp [act]

theorem Lines.act_dia (r : ∀ j, D j → L.Kˣ) (j : J) (x : X) (k : D j) :
    f.act (fun j => dia (r j)) j x k = r j k * f j x k := by simp [act, dia, mulVec_diagonal]

end

namespace Stage

variable [Fintype J] (S : Stage L X J)

section basic
variable [∀ j, Finite (D j)]

abbrev fam (f : Lines L X D) : Fam L.K X :=
  S.c.tmul (Fam.tpi (fun j => Fam.atom (S.h j) (fun k x => f j x k)))

def val (f : Lines L X D) : WithBot ℝ := L.price.val (S.fam f).lay (S.fam f).total

theorem total_apply [Fintype X] (f : Lines L X D) (p : S.c.idx × (∀ j, D j)) :
    (S.fam f).total p = ∑ x, S.c.coeff x p.1 * ∏ j, f j x (p.2 j) := Fam.total_apply _ _

variable [Finite X] {f : Lines L X D}

theorem val_scale (f g : Lines L X D) (a : J → L.K) (ha : ∀ j, a j ≠ 0)
    (he : ∀ j x k, g j x k = a j * f j x k) : S.val g = S.val f + ↑(∑ j, log (L.av (a j))) := by
  let := Fintype.ofFinite X
  have e : (S.fam g).total = (∏ j, a j) • (S.fam f).total := by
    funext p
    simp [total_apply, he, Finset.prod_mul_distrib, Finset.mul_sum, mul_left_comm]
  rw [val, e, FlexPrice.val_smul, add_comm]
  congr 1
  rw [map_prod, logBot_prod, WithBot.coe_sum]
  exact Finset.sum_congr rfl fun j _ => logBot_of_ne_zero (L.av.pos (ha j)).ne'

theorem val_eq_ord [Nonempty X] (M : J → Leg L X) {b : Body L X} (hc : b.Gen S.c) (hb : b.Sep)
    (hf : ∀ j, (M j).Gen (fun k x => f j x k)) :
    S.val f = ↑(b + ∑ j, (M j).atSite (S.h j)).ord := by
  exact Proof.val_ord (hc.add (Body.gen_sum (fun j => (hf j).atSite (S.h j)))) (hb.add_right _)

-- Adapts (modified) `Leg.Gen.sim` to legs without unit.
theorem val_mono [∀ j, Finite (E j)] {g : Lines L X E} (h : ∀ j k, (fun x => f j x k) ∈
      Submodule.span L.int (Set.range (fun i x => g j x i))) :
    S.val f ≤ S.val g := by
  refine Proof.val_le_of_sim ((Fam.sim_refl S.c).tmul (Fam.Sim.tpi fun j => ?_))
  let := Fintype.ofFinite (E j)
  choose a ha using fun k => (Submodule.mem_span_range_iff_exists_fun _).mp (h j k)
  refine Fam.sim_iff.mpr ⟨(fun p => a p.2 p.1), Layout.At.pure (s := S.h j) ?_, ?_⟩
  · intro p q h; dsimp only; rw [h.1 rfl, h.2 rfl]
  · intro x k
    refine (congrFun (ha k).symm x).trans ?_
    rw [Finset.sum_apply]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem val_le_ord [Nonempty X] (M : J → Leg L X) {b : Body L X} (hc : b.Gen S.c) (hb : b.Sep)
    (hf : ∀ j k, (fun x => f j x k) ∈ (M j).space) :
    S.val f ≤ ↑(b + ∑ j, (M j).atSite (S.h j)).ord := by
  choose n g hg using fun j => (M j).exists_gen
  rw [← S.val_eq_ord (f := fun j x k => g j k x) M hc hb hg]
  exact S.val_mono (fun j k => (hg j).symm.le (hf j k))

theorem val_le_reindex {g : Lines L X D} (e : Equiv.Perm X) (hc : (S.c.comap e).Sim L.int S.c)
    (hf : ∀ j x, f j x = g j (e x)) : S.val f ≤ S.val g := by
  have hs : ((S.fam g).comap e).Sim L.int (S.fam f) := by
    rw [show f = fun j x => g j (e x) from funext fun j => funext (hf j)]
    exact hc.tmul (Fam.sim_refl (Fam.tpi (fun j => Fam.atom (S.h j) (fun k x => g j (e x) k))))
  have ht : ((S.fam g).comap e).total = (S.fam g).total := by
    let := Fintype.ofFinite X
    funext p
    rw [Fam.total_apply, Fam.total_apply]
    exact Fintype.sum_equiv e _ _ fun _ => rfl
  rw [val, val, ← ht]
  exact Proof.val_le_of_sim hs

end basic

section proj

variable [Finite X] [∀ j, Finite (D j)]
variable {A : Type} [Fintype A] [DecidableEq A] [Nonempty A]

/-- Find a high-priced block among those indexed by the per-line labels. -/
theorem proj {s : Finset Plane} (hs : s.Nonempty) (hc : S.c.lay.supp ⊆ s) (hh : ∀ j, S.h j ∈ s)
    (label : ∀ j, D j → A) (f : Lines L X D) :
    ∃ d : J → A, S.val f ≤
      S.val (fun j x k => if label j k = d j then f j x k else 0) +
      ↑(Flat.width s * log (Nat.card (J → A))) := by
  classical
  have hL : (S.fam f).lay.supp ⊆ s := by
    refine (Layout.supp_prod ..).trans (Set.union_subset hc ?_)
    refine (Layout.supp_pi ..).trans (Set.iUnion_subset fun j => ?_)
    exact (Layout.supp_atom ..).trans (Set.singleton_subset_iff.mpr (hh j))
  let F (d : J → A) : Lines L X D := fun j x k =>
    if label j k = d j then f j x k else 0
  have hsum : ∑ d, (S.fam (F d)).total = (S.fam f).total := by
    let := Fintype.ofFinite X
    funext p
    refine (Finset.sum_apply p _ (fun d => (S.fam (F d)).total)).trans ?_
    simp only [total_apply, F]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp [← Finset.mul_sum, ← Fintype.prod_sum (κ := fun _ => A)
      (fun j a => if label j (p.2 j) = a then f j x (p.2 j) else 0)]
  rw [Nat.card_eq_fintype_card, val, ← hsum]
  exact L.price.exists_term hs hL _

end proj

variable [Finite X] [∀ j, Fintype (D j)] [∀ j, DecidableEq (D j)]

theorem val_act_le (f : Lines L X D) (A : ∀ j, GL (D j) L.K) (b : J → ℝ)
    (hb : ∀ j, Size L.av (A j) (exp (b j))) : S.val (f.act A) ≤ S.val f + ↑(∑ j, b j) := by
  choose a ha using fun j => L.onto _ (exp_pos (b j))
  have n (j) : a j ≠ 0 := L.av.pos_iff.mp (by rw [ha]; exact exp_pos _)
  let g : Lines L X D := fun j x k => a j * f j x k
  have e := S.val_scale f g a n (fun _ _ _ => rfl)
  simp_rw [ha, log_exp] at e
  rw [← e]
  refine S.val_mono fun j k => ?_
  have hi (i) : A j k i / a j ∈ L.int := by
    simpa only [L.mem_int, map_div₀, ha, div_le_one (exp_pos _)] using hb j k i
  apply (Submodule.mem_span_range_iff_exists_fun _).mpr
  refine ⟨fun i => ⟨_,hi i⟩, ?_⟩
  funext x
  rw [Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (A j k i / a j) * (a j * _) = _
  rw [← mul_assoc, div_mul_cancel₀ _ (n j)]

private theorem val_half {Y : Type} [Finite Y] (M : Layout Plane Y) (T d₀ d₁ : Y → L.K)
    (h₀ : M.Pure d₀) (h₁ : M.Pure d₁) (n₀ : ∀ y, d₀ y ≠ 0) (n₁ : ∀ y, d₁ y ≠ 0)
    (hn : ∀ y, log (L.av (d₀ y)) + log (L.av (d₁ y)) = 0) :
    L.price.val M T ≤ max (L.price.val M (T*d₀)) (L.price.val M (T*d₁)) := by
  by_cases h : T = 0
  · simp [h]
  obtain ⟨y,hy⟩ := Function.ne_iff.mp h
  rw [L.price.val_eq_real _ h,
    L.price.val_eq_real _ (Function.ne_iff.mpr ⟨y,mul_ne_zero hy (n₀ y)⟩),
    L.price.val_eq_real _ (Function.ne_iff.mpr ⟨y,mul_ne_zero hy (n₁ y)⟩),
    ← WithBot.coe_max, WithBot.coe_le_coe]
  have k := L.core.diag (M.map (fun a => (a,a))) T d₀ d₁
    (t := 1/2) (by constructor <;> norm_num) (h₀.map _) (h₁.map _) n₀ n₁
    (fun y => by rw [sub_half, ← mul_add, hn, mul_zero])
  simp only [← Layout.map_comp, Function.comp_def, ← add_smul,
    sub_add_cancel, one_smul, show M.map (fun x => x) = M from M.map_id] at k
  refine k.trans ?_
  rw [sub_half, ← mul_add, one_div, inv_mul_eq_div, div_le_iff₀ zero_lt_two, mul_two]
  exact add_le_add (le_max_left ..) (le_max_right ..)

theorem val_mid_aux (f : Lines L X D) (r s : ∀ j, D j → L.Kˣ)
    (hn : ∀ j i, sp L.av (r j i) + sp L.av (s j i) = 0) :
    S.val f ≤ max (S.val (f.act (fun j => dia (r j)))) (S.val (f.act (fun j => dia (s j)))) := by
  let d (t : ∀ j, D j → L.Kˣ) (p : (S.fam f).idx) := ∏ j, (t j (p.2 j) : L.K)
  have pure (t) : (S.fam f).lay.Pure (d t) :=
    Layout.pure_prod fun j _ => Layout.At.pure (s := S.h j) fun p q h =>
      congrArg (fun k => (t j k : L.K)) (h.2 j rfl)
  have ne (t) (p) : d t p ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun _ _ => Units.ne_zero _)
  have e (t) : (S.fam (f.act (fun j => dia (t j)))).total = (S.fam f).total * d t := by
    let := Fintype.ofFinite X
    funext p
    simp [total_apply, d, Lines.act_dia, Finset.prod_mul_distrib, Finset.sum_mul,
      mul_assoc, mul_comm]
  unfold val
  rw [e, e]
  apply val_half _ _ _ _ (pure r) (pure s) (ne r) (ne s)
  intro p
  unfold d
  rw [map_prod, map_prod, log_prod, log_prod, ← Finset.sum_add_distrib]
  · exact Finset.sum_eq_zero fun j _ => hn j _
  all_goals exact fun _ _ => L.av.eq_zero.not.mpr (Units.ne_zero _)

theorem val_mid (f : Lines L X D) (r m : ∀ j, D j → L.Kˣ)
    (hm : ∀ j i, sp L.av (m j i) = sp L.av (r j i) / 2) :
    S.val (f.act (fun j => dia (m j))) ≤
      max (S.val f) (S.val (f.act (fun j => dia (r j)))) := by
  have h := S.val_mid_aux (f.act (fun j => dia (m j))) m⁻¹ (r*m⁻¹) (by
    intro j i
    simp only [Pi.inv_apply, Pi.mul_apply, sp_inv, sp_mul, hm]
    rw [← sub_eq_add_neg, sub_half, neg_add_cancel])
  rw [← Lines.act_mul, ← Lines.act_mul] at h
  rw [show (fun j => dia (m⁻¹ j)) * (fun j => dia (m j)) = 1 by
        funext; simp,
      show (fun j => dia ((r*m⁻¹) j)) * (fun j => dia (m j)) = fun j => dia (r j) by
        funext; simp,
      Lines.act_one] at h
  exact h

variable {W : Type} (f : W → Lines L X D)

/--
Determinant price inequality with exact equivariance of a *set*
of tensors. Use their common sublevel sets directly.
-/
theorem det [∀ j, Nonempty (D j)] {Γ : Type} (U : Γ → ∀ j, GL (D j) L.K)
    (hu : ∀ g j, Iso L.av (U g j))
    (hsymm : ∀ w g, ∃ w' : W, ∃ e : Equiv.Perm X,
      (S.c.comap e).Sim L.int S.c ∧ ∀ j x, (f w).act (U g) j x = f w' j (e x))
    (loss : J → ℝ) (hs : ∀ j, SpanTest L.av (fun g => U g j) (loss j))
    (A : ∀ j, GL (D j) L.K) (w₀ : W) {r t : ℝ} (lo : ↑r ≤ S.val (f w₀))
    (hi : ∀ w, S.val ((f w).act A) ≤ ↑t) :
    r + ∑ j, (lcd L.av (A j) / Fintype.card (D j) - loss j) ≤ t := by
  let P (A : ∀ j, GL (D j) L.K) (x : ℝ) := ∀ w, S.val ((f w).act A) ≤ ↑x
  have hP : MatrixPrice L.av P := by
    constructor
    · intro A B x b hb hx w
      rw [Lines.act_mul, WithBot.coe_add]
      exact (S.val_act_le _ A b hb).trans (add_le_add (hx w) le_rfl)
    · intro B x r m hm hx hy w
      change S.val ((f w).act ((fun j => dia (m j)) * B)) ≤ _
      rw [Lines.act_mul]
      refine (S.val_mid _ r m hm).trans (max_le (hx w) ?_)
      rw [← Lines.act_mul]
      exact hy w
  refine det_bound L.ultra (sp_surjective L.av L.onto) hP U hu ?_ loss hs A hi
    (fun x hx => WithBot.coe_le_coe.mp (lo.trans (by simpa using hx w₀)))
  intro B g hx w
  obtain ⟨w', e, he, hf⟩ := hsymm w g
  rw [Lines.act_mul]
  exact (S.val_le_reindex e he (fun j x => congrArg ((B j).val.mulVec ·) (hf j x))).trans (hx w')

end Stage

end OAI.NumberTheory.Beal.Degree
