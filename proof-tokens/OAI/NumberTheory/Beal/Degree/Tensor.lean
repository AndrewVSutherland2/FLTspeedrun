-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.Degree.SingularValues
import OAI.NumberTheory.Beal.Cone.Ordinary
import OAI.NumberTheory.Beal.Gauss.Diagonal
noncomputable section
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
theorem hinge_max (hv : IsNonarchimedean v) (hs : Sing v A d) (he : TDiag v A e) u :
    ∑ i, max (sp v <| e i) (sp v u) ≤ ∑ i, max (sp v <| d i) (sp v u) := by
  obtain ⟨R,ir,t,td⟩ := he
  let M : Matrix .. := .of fun i j =>
    if sp v u ≤ sp v (e i) then (A*R) i j else if i=j then u else 0
  obtain ⟨P,Q,hp,hq,hA⟩ := hs.right hv ir
  rw [← exp_le_exp, ← (by
    rw [(by
    intro σ hn
    apply t σ
    intro j h he
    apply hn j h
    simp only [M, of_apply, he, ite_eq_right h, ite_self] : Tri M).det, map_prod, exp_sum]
    apply Finset.prod_congr rfl
    intro i _
    by_cases hi : sp v u ≤ sp v (e i) <;>
      simp only [M, of_apply, hi, ite_true, ite_false, td] <;> grind [exp_sp] : v M.det = exp _),
        exp_sum, ← (by
    rw [det_mul, map_mul, ← exp_lcd, hq.inv.lcd_zero hv, exp_zero, mul_one] : v (M * Q⁻¹.val).det =
      v M.det)]
  apply av_det_le v hv
  intro i j
  by_cases hi : sp v u ≤ sp v (e i)
  have heq : (M * Q⁻¹.val) i j = (P * dia d) i j
  rw [← mul_inv_cancel_right (P * dia d) Q, ← hA]
  simp only [Units.val_mul, Matrix.mul_apply, M, of_apply, ite_eq_left hi]
  rw [heq, mul_dia, map_mul]
  apply le_trans <| mul_le_of_le_one_left (v.nonneg _) <| hp.1 ..
  simpa  [← exp_sp] 
  rw [(by
    simp [Matrix.mul_apply, M, hi, ite_mul] : (M * Q⁻¹.val) i j = u * Q⁻¹ i j), map_mul]
  apply le_trans <| mul_le_of_le_one_right (v.nonneg _) <| hq.2 ..
  simpa  [← exp_sp] 

def energy (v : AbsoluteValue K ℝ) (d : n → Kˣ)  :=
  ∑ j, ∑ i, 2 * max (sp v <| d i) (sp v <| d j)

/-- Use each midpoint log singular value as a determinant threshold. The two
endpoints pay at least twice the midpoint maximum at every entry, with a
surplus equal to the absolute shift on the diagonal. -/
theorem mid_energy (hv : IsNonarchimedean v)
    (hs : Sing v A d) r m (hr : Sing v (dia r * A) d)
    (hm : ∀ i, sp v (m i) = sp v (r i) / 2) (he : TDiag v (dia m * A) e) :
    energy v e + ∑ i, |sp v <| m i| ≤ energy v d := by
  let a := m⁻¹ * e
  have ha := he.left m⁻¹
  simp at ha
  let F u i := max (sp v <| a i) (sp v u) + max (sp v <| (r * a) i) (sp v u)
  have low u i : 2 * max (sp v <| e i) (sp v u) ≤ F u i ∧
      (u = e i → F u i = 2 * max (sp v <| e i) (sp v u) + |sp v <| m i|)
  grind [Pi.mul_apply, Pi.inv_apply, sp_mul, sp_inv]
  have high u : ∑ i, F u i ≤ ∑ i, 2 * max (sp v <| d i) (sp v u)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, two_mul]
  exact add_le_add (hinge_max hv hs ha u) <| hinge_max hv hr (ha.left r) u
  unfold energy
  calc
    _ ≤ ∑ j, ∑ i, F (e j) i := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro j _
      rw [← le_sub_iff_add_le', ← Finset.sum_sub_distrib]
      apply le_trans _ <| Finset.single_le_sum (by grind)
        <| Finset.mem_univ j
      grind
    _ ≤ ∑ j, ∑ i, 2 * max (sp v <| d i) (sp v <| e j) := Finset.sum_le_sum <| by simp_all
    _ ≤ _ := by
      rw [Finset.sum_comm]
      exact Finset.sum_le_sum fun j _ =>
        le_trans (Finset.sum_le_sum fun i _ => by grind) <| high _
end hinge

section SAT
variable {J K : Type} [Fintype J] [Field K]
variable {D : J → Type} [∀ j, Fintype (D j)] [∀ j, DecidableEq (D j)]
/--
Sublevel sets of a matrix price. Left multiplication adds the sum
of entry bounds to the threshold. Row scalings preserve the sublevel
at the midpoint whenever both endpoints belong.
-/
structure MatrixPrice v (f : (∀ j, GL (D j) K) → ℝ → Prop)  where
  left A B {t } (b : J → ℝ) (hb : ∀ j, Size v (A j) <| exp <| b j) :
    f B t → f (A*B) (t + ∑ j, b j)
  mid A {t } (r m : ∀ j, D j → Kˣ)
      (hm : ∀ j i, sp v (m j i) = sp v (r j i) / 2) :
    f A t → f (fun j => dia (r j) * A j) t → f (fun j => dia (m j) * A j) t

variable {v : AbsoluteValue K ℝ} {f : (∀ j, GL (D j) K) → ℝ → Prop} {t : ℝ}
theorem MatrixPrice.iso (hf : MatrixPrice v f) A B (ha : ∀ j, Iso v <| A j) :
    f B t → f (A * B) t := by
  simpa using hf.left A B  (fun _ => 0) fun j => exp_zero ▸ (ha j).1

def total (v : AbsoluteValue K ℝ) (d : ∀ j, D j → Kˣ)  := ∑ j, energy v (d j)
theorem min_energy (hv : IsNonarchimedean v)
    A (hA : f A t) {δ } (hδ : 0 < δ) :
    ∃ B d, f B t ∧ (∀ j, lcd v (B j) = lcd v (A j)) ∧
      (∀ j, Sing v (B j) <| d j) ∧
      ∀ C e, f C t → (∀ j, lcd v (C j) = lcd v (B j)) →
        (∀ j, Sing v (C j) <| e j) → total v d ≤ total v e + δ := by
  let S  := {x | ∃ B d, f B t ∧ (∀ j, lcd v (B j) = lcd v (A j)) ∧
    (∀ j, Sing v (B j) <| d j) ∧ x = total v d}
  have hb : BddBelow S
  use ∑ j, ∑ _i : D j, 2 * lcd v (A j)
  rintro _ ⟨B, d, _, h, hs, rfl⟩
  refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => ?_
  rw [← h, ← (hs j).sum hv, Finset.mul_sum]
  grind [Finset.sum_le_sum]
  obtain ⟨_,⟨B,d,hf,hl,hd,rfl⟩,h⟩ := exists_lt_of_csInf_lt (by
    choose d hd using fun j => exists_sing hv <| A j
    exact ⟨_,A,d,hA,by simp,hd,rfl⟩ : S.Nonempty) <| lt_add_of_pos_right _ hδ
  use B, d, hf, hl, hd
  intro C e hc hl' he
  exact h.le.trans <| add_le_add_left (csInf_le hb <| by grind) _

/-- There is a tuple B in the given price sublevel and with fixed determinant prices that
conjugates every allowed symmetry into the exp(2δ)-ball.
-/
theorem near_center (hv : IsNonarchimedean v) (ho : Function.Surjective <| sp v)
    (hf : MatrixPrice v f) A (hA : f A t) {δ } (hδ : 0 < δ) :
    ∃ B, f B t ∧ (∀ j, lcd v (B j) = lcd v (A j)) ∧
      ∀ U, (∀ j, Iso v <| U j) → f (B * U) t →
      ∀ j, Size v (B j * U j * (B j)⁻¹) <| exp <| 2 * δ := by
  obtain ⟨B,d,hBA,hBl,hBd,hmin⟩ := min_energy hv A hA hδ
  use B, hBA, hBl
  intro U hu hu'
  choose r hr using fun j => exists_sing hv <| B j * U j * (B j)⁻¹
  choose P Q hp hq heq using hr
  choose m hm using fun j i => ho _
  let C j := dia (m j) * (Q j * B j)
  have hr j : Sing .. := ⟨_,_,hp j,hq j,heq j⟩
  have endpoint j : dia (r j) * (Q j * B j) = (P j)⁻¹ * (B j * U j)
  rw [eq_inv_mul_iff_mul_eq, ← mul_assoc, ← mul_assoc, ← heq, inv_mul_cancel_right]
  have hc  := by
    apply hf.mid _ r m hm <| hf.iso Q B hq hBA
    rw [show (fun j => dia _ * (Q*B) j) = P⁻¹ * (B*U) from funext endpoint]
    exact hf.iso _ _ (fun j => (hp j).inv) hu'
  have hcl j : lcd v (C j) = lcd v (B j)
  simp [C, lcd_mul, lcd_dia, hm, ← Finset.sum_div, (hr j).sum hv, lcd_inv,
    (hu j).lcd_zero hv, (hq j).lcd_zero hv]
  choose e he het using fun j => exists_sing_tri hv <| C j
  let Dm j := ∑ i, |sp v <| m j i|
  intro j
  apply (hr j).size hv
  intro i
  rw [← div_le_iff₀' <| by norm_num, ← hm ..]
  exact (le_abs_self _).trans <| (Finset.single_le_sum 
    (by simp) <| Finset.mem_univ i).trans <| (Finset.single_le_sum 
      fun _ _ => by positivity (Finset.mem_univ j)).trans <| le_of_add_le_add_left <| (by
    rw [total, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j _
    apply mid_energy hv ((hBd j).left hv <| hq j) _ _ _ (hm j) <| het j
    simpa  [endpoint] using ((hBd j).right hv <| hu j).left hv (hp j).inv : total .. + ∑ j, Dm j ≤
      total ..).trans <| hmin C e hc hcl he

/-- Quantitative span in dual form: a test on the given matrices controls
the test on every matrix unit. `loss` is a log-price additive loss. -/
def SpanTest {n Γ : Type} [Fintype n] [DecidableEq n] (v : AbsoluteValue K ℝ)
    (U : Γ → GL n K) (loss : ℝ)  :=
  ∀ (x : n → n → K) b,
    (∀ g, v (∑ i, ∑ j, x i j * U g i j) ≤ exp b) →
    ∀ i j, v (x i j) ≤ exp (b + loss)

theorem inv_of_span {n Γ } [Fintype n] [DecidableEq n] [Nonempty n]
    (hv : IsNonarchimedean v) {U : Γ → GL n K} {loss }
    (hs : SpanTest v U loss) B b (h : ∀ g, Size v (B * U g * B⁻¹) <| exp b) :
    Size v B⁻¹ <| exp <| b + loss - lcd v B / Fintype.card n := by
  obtain ⟨⟨j,i⟩,_,hm⟩ := Finset.exists_max_image Finset.univ
    (fun p : n × n => v <| B p.1 p.2) Finset.univ_nonempty
  intro k l
  rw [exp_sub, le_div_iff₀' <| exp_pos _]
  apply (mul_le_mul_of_nonneg_right (by
    have hn : Fintype.card n ≠ 0 := Fintype.card_ne_zero
    apply le_of_pow_le_pow_left₀ hn <| v.nonneg _
    rw [← exp_nat_mul, mul_div_cancel₀ _ <| Nat.cast_ne_zero.mpr hn]
    exact (by
    intro 
    simp_all : Size v B <| v <| B j i).det_le hv) <| v.nonneg _).trans
  rw [← map_mul]
  apply hs _ b _ i k
  intro g
  refine le_trans (congrArg v ?_).le <| h g j l
  simp [mul_assoc, Units.val_mul, Matrix.mul_apply, Finset.mul_sum, mul_comm, mul_left_comm]

open Filter Topology
theorem det_bound [∀ j, Nonempty <| D j]
    (hv : IsNonarchimedean v) (ho : Function.Surjective <| sp v) (hf : MatrixPrice v f)
    {Γ } (U : Γ → ∀ j, GL _ K)
    (hu : ∀ g j, Iso v <| U g j) (hi : ∀ B g, f B t → f (B * U g) t)
    (loss : J → ℝ) (hs : ∀ j, SpanTest v (fun g => U g j) <| loss j)
    A (hA : f A t) {r } (hr : ∀ x, f 1 x → r ≤ x) :
    r + ∑ j, (lcd v (A j) / Fintype.card (D j) - loss j) ≤ t := by
  let fees δ j := 2*δ + loss j - lcd v (A j) / Fintype.card (D j)
  let bound δ := t + ∑ j, fees δ j
  have pos δ (hδ : 0 < δ) : r ≤ bound δ
  obtain ⟨B,hBA,hBl,hconj⟩ := near_center hv ho hf A hA hδ
  apply hr
  rw [← inv_mul_cancel B]
  apply hf.left _ _ _ _ hBA
  intro j
  unfold fees
  rw [← hBl]
  apply inv_of_span hv <| hs j
  simp_all
  have atZero  := ge_of_tendsto (((by fun_prop : Continuous bound).tendsto 0).mono_left
    nhdsWithin_le_nhds : Tendsto bound (𝓝[>] 0) _) <| eventually_nhdsWithin_of_forall pos
  grind [le_sub_iff_add_le, sub_eq_add_neg, Finset.sum_neg_distrib, mul_zero, zero_add, neg_sub]
end SAT
end

open Cone Real Matrix OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor
structure Stage (L : PriceModel) (X J : Type) where
  c : Fam L.K X
  h : J → Plane

variable {L : PriceModel} {X J : Type} {D E : J → Type}
abbrev Lines (L : PriceModel) (X : Type) {J : Type} (D : J → Type) := ∀ j, X → D j → L.K
def Lines.act [∀ j, Fintype <| D j] [∀ j, DecidableEq <| D j]
    (f : Lines L X D) (A : ∀ j, GL (D j) L.K) : Lines L X D := fun j x => (A j).val *ᵥ f j x

section
variable [∀ j, Fintype (D j)] [∀ j, DecidableEq (D j)] (f : Lines L X D)
@[simp] theorem Lines.act_one : f.act 1 = f := by funext ; simp [act]
theorem Lines.act_mul A B : f.act (A*B) = (f.act B).act A := by
  funext 
  simp [act]

theorem Lines.act_dia (r : ∀ j, D j → L.Kˣ) j x k :
    f.act (fun j => dia <| r j) j x k = r j k * f j x k := by simp [act, dia, mulVec_diagonal]
end

namespace Stage
variable [Fintype J] (S : Stage L X J)
section basic
variable [∀ j, Finite (D j)]
abbrev fam (f : Lines L X D)  :=
  S.c.tmul <| Fam.tpi fun j => Fam.atom (S.h j) fun k x => f j x k
def val (f : Lines L X D)  := L.price.val (S.fam f).lay (S.fam f).total
theorem total_apply [Fintype X] f (p : S.c.idx × ∀ j, D j) :
    (S.fam f).total p = ∑ x, S.c.coeff x p.1 * ∏ j, f j x (p.2 j) := Fam.total_apply ..

variable [Finite X] {f : Lines L X D}
theorem val_scale (f g : Lines L X D) (a : J → L.K) (ha : ∀ j, a j ≠ 0)
    (he : ∀ j x k, g j x k = a j * f j x k) : S.val g = S.val f + ↑(∑ j, log (L.av <| a j)) := by
  let := Fintype.ofFinite X
  rw [val, (by
    funext 
    simp_all [total_apply, Finset.prod_mul_distrib, Finset.mul_sum, mul_left_comm] : (S.fam g).total
      = (∏ j, a j) • (S.fam f).total), FlexPrice.val_smul, add_comm]
  congr 
  rw [map_prod, logBot_prod, WithBot.coe_sum]
  apply Finset.sum_congr rfl
  intro j _
  apply logBot_of_ne_zero
  simp_all

theorem val_eq_ord [Nonempty X] (M : J → Leg ..) {b } (hc : b.Gen S.c) (hb : b.Sep)
    (hf : ∀ j, (M j).Gen fun k x => f j x k) :
    S.val f = ↑(b + ∑ j, (M j).atSite (S.h j)).ord := Proof.val_ord (hc.add <| Body.gen_sum fun j =>
      (hf j).atSite _) <| hb.add_right _

-- Adapts (modified) `Leg.Gen.sim` to legs without unit.
theorem val_mono [∀ j, Finite <| E j] {g : Lines L X E} (h : ∀ j k, (fun x => f j x k) ∈
      Submodule.span L.int (Set.range fun i x => g j x i)) :
    S.val f ≤ S.val g := by
  refine Proof.val_le_of_sim <| (Fam.sim_refl S.c).tmul <| Fam.Sim.tpi fun j => ?_
  let := Fintype.ofFinite <| E j
  choose a ha using fun k => (Submodule.mem_span_range_iff_exists_fun _).mp <| h j k
  refine Fam.sim_iff.mpr ⟨fun p => a p.2 p.1, Layout.At.pure (s := S.h j) ?_, ?_⟩
  intro ; simp_all
  intro x k
  apply (congrFun (ha k).symm x).trans
  simp
  exact Finset.sum_congr rfl fun _ _ => mul_comm ..

theorem val_le_ord [Nonempty X] (M : J → Leg ..) {b } (hc : b.Gen S.c) (hb : b.Sep)
    (hf : ∀ j k, (fun x => f j x k) ∈ (M j).space) :
    S.val f ≤ ↑(b + ∑ j, (M j).atSite (S.h j)).ord := by
  choose n g hg using fun j => (M j).exists_gen
  exact S.val_eq_ord  M hc hb hg ▸ S.val_mono fun j k => (hg j).symm.le <| hf ..

theorem val_le_reindex {g } (e : Equiv.Perm X) (hc : (S.c.comap e).Sim L.int S.c)
    (hf : ∀ j x, f j x = g j (e x)) : S.val f ≤ S.val g := by
  have hs : ((S.fam g).comap e).Sim L.int <| S.fam f
  rw [show f = fun j x => g j <| e x from by grind]
  exact hc.tmul <| Fam.sim_refl <| Fam.tpi fun j => Fam.atom _ fun k x => g j (e x) k
  rw [val, val, ← (by
    let := Fintype.ofFinite X
    funext 
    rw [Fam.total_apply, Fam.total_apply]
    exact Fintype.sum_equiv e _ _ fun _ => rfl : ((S.fam g).comap e).total = (S.fam g).total)]
  exact Proof.val_le_of_sim hs
end basic

section proj
variable [Finite X] [∀ j, Finite (D j)]
variable {A : Type} [Fintype A] [DecidableEq A] [Nonempty A]
/-- Find a high-priced block among those indexed by the per-line labels. -/
theorem proj {s : Finset Plane} (hs : s.Nonempty) (hc : S.c.lay.supp ⊆ s) (hh : ∀ j, S.h j ∈ s)
    (label : ∀ j, D j → A) f :
    ∃ d : J → A, S.val f ≤
      S.val (fun j x k => if label j k = d j then f j x k else 0) +
      ↑(Flat.width s * log (Nat.card <| J → A)) := by
  classical
  have hL : (S.fam f).lay.supp ⊆ s
  refine (Layout.supp_prod ..).trans <| Set.union_subset hc ?_
  refine (Layout.supp_pi ..).trans <| Set.iUnion_subset fun j => ?_
  apply (Layout.supp_atom ..).trans
  grind
  let F (d : J → A)  := fun j x k =>
    if label j k = d j then f j x k else 0
  rw [Nat.card_eq_fintype_card, val, ← (by
    let := Fintype.ofFinite X
    funext p
    apply (Finset.sum_apply ..).trans
    simp only [total_apply, F]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    simp [← Finset.mul_sum, ← Fintype.prod_sum 
      fun j a => if label j (p.2 j) = a then f j x <| p.2 j else 0] : ∑ d, (S.fam <| F d).total =
        (S.fam f).total)]
  apply L.price.exists_term <;> assumption
end proj

variable [Finite X] [∀ j, Fintype (D j)] [∀ j, DecidableEq (D j)]
theorem val_act_le f (A : ∀ j, GL (D j) L.K) (b : J → ℝ)
    (hb : ∀ j, Size L.av (A j) <| exp <| b j) : S.val (f.act A) ≤ S.val f + ↑(∑ j, b j) := by
  choose a ha using fun j => L.onto _ <| exp_pos <| b j
  have n j : a j ≠ 0
  apply L.av.pos_iff.mp
  rw [ha]; exact exp_pos _
  have e := S.val_scale f (fun j x k => a j * f j x k) a n <| by grind
  simp_rw [ha, log_exp] at e
  rw [← e]
  apply S.val_mono
  intro j k
  have hi i : A j k i / a j ∈ L.int
  simpa  [L.mem_int, ha, div_le_one <| exp_pos _] using hb ..
  apply (Submodule.mem_span_range_iff_exists_fun _).mpr
  use fun i => ⟨_,hi i⟩
  funext 
  rw [Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  change A j k i / a j * (a j * _) = _
  grind

theorem val_half {Y } [Finite Y] M (T d₀ d₁ : Y → L.K)
    (h₀ : M.Pure d₀) (h₁ : M.Pure d₁) (n₀ : ∀ y, d₀ y ≠ 0) (n₁ : ∀ y, d₁ y ≠ 0)
    (hn : ∀ y, log (L.av <| d₀ y) + log (L.av <| d₁ y) = 0) :
    L.price.val M T ≤ max (L.price.val M <| T*d₀) (L.price.val M <| T*d₁) := by
  by_cases h : T = 0
  simp_all
  obtain ⟨y,hy⟩ := Function.ne_iff.mp h
  rw [L.price.val_eq_real _ h,
    L.price.val_eq_real _ <| Function.ne_iff.mpr ⟨y,by simp_all⟩,
    L.price.val_eq_real _ <| Function.ne_iff.mpr ⟨y,by simp_all⟩,
    ← WithBot.coe_max, WithBot.coe_le_coe]
  have k := L.core.diag (M.map fun a => (a,a)) T d₀ d₁
    (t := 1/2) (by norm_num) (h₀.map _) (h₁.map _) n₀ n₁
    fun y => by linear_combination hn y / 2
  simp  [← Layout.map_comp, Function.comp_def, ← add_smul,
    sub_add_cancel, one_smul, show M.map (fun x => x) = M from M.map_id] at k
  grind

theorem val_mid_aux f (r s : ∀ j, D j → L.Kˣ)
    (hn : ∀ j i, sp L.av (r j i) + sp L.av (s j i) = 0) :
    S.val f ≤ max (S.val <| f.act fun j => dia <| r j) (S.val <| f.act fun j => dia <| s j) := by
  let d (t : ∀ j, D j → L.Kˣ) (p : (S.fam f).idx) := ∏ j, (t j <| p.2 j : L.K)
  have pure t : (S.fam f).lay.Pure <| d t :=
    Layout.pure_prod fun j _ => Layout.At.pure (s := S.h j) fun p q h =>
      by simp_all
  have ne t p : d t p ≠ 0
  apply Finset.prod_ne_zero_iff.mpr
  simp
  have e t : (S.fam <| f.act fun j => dia <| t j).total = (S.fam f).total * d t
  let := Fintype.ofFinite X
  funext 
  simp [total_apply, d, Lines.act_dia, Finset.prod_mul_distrib, Finset.sum_mul,
    mul_assoc, mul_comm]
  unfold val
  rw [e, e]
  apply val_half _ _ _ _ (pure r) (pure s) (ne r) <| ne s
  intro 
  rw [map_prod, map_prod, log_prod, log_prod, ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun j _ => hn ..
  all_goals simp

theorem val_mid f (r m : ∀ j, D j → L.Kˣ)
    (hm : ∀ j i, sp L.av (m j i) = sp L.av (r j i) / 2) :
    S.val (f.act fun j => dia <| m j) ≤
      max (S.val f) (S.val <| f.act fun j => dia <| r j) := by
  have h := S.val_mid_aux (f.act fun j => dia <| m j) m⁻¹ (r*m⁻¹) <| by
    intro j i
    simp  [Pi.inv_apply, Pi.mul_apply, sp_inv, sp_mul, hm]
    ring
  rw [← Lines.act_mul, ← Lines.act_mul, show (fun j => dia _) * (fun j => dia _) = 1 by
        funext; simp,
      show (fun j => dia _) * (fun j => dia _) = fun j => dia <| r j by
        funext; simp,
      Lines.act_one] at h
  assumption

variable {W : Type} (f : W → Lines L X D)
/--
Determinant price inequality with exact equivariance of a *set*
of tensors. Use their common sublevel sets directly.
-/
theorem det [∀ j, Nonempty <| D j] {Γ } (U : Γ → ∀ j, GL _ L.K)
    (hu : ∀ g j, Iso L.av <| U g j)
    (hsymm : ∀ w g, ∃ w' , ∃ e : Equiv.Perm X,
      (S.c.comap e).Sim L.int S.c ∧ ∀ j x, (f w).act (U g) j x = f w' j (e x))
    (loss : J → ℝ) (hs : ∀ j, SpanTest L.av (fun g => U g j) <| loss j)
    A w₀ {r t : ℝ} (lo : ↑r ≤ S.val (f w₀))
    (hi : ∀ w, S.val ((f w).act A) ≤ ↑t) :
    r + ∑ j, (lcd L.av (A j) / Fintype.card (D j) - loss j) ≤ t := by
  let P A (x : ℝ) := ∀ w, S.val ((f w).act A) ≤ ↑x
  apply det_bound L.ultra (sp_surjective L.av L.onto) (by
    constructor
    intro A B x b hb hx w
    rw [Lines.act_mul]
    exact (S.val_act_le _ A b hb).trans <| add_le_add (hx w) le_rfl
    intro B x r m hm hx hy w
    change S.val ((f w).act <| (fun j => dia <| m j) * B) ≤ _
    rw [Lines.act_mul]
    refine (S.val_mid _ r m hm).trans <| max_le (hx w) ?_
    rw [← Lines.act_mul]
    exact hy w : MatrixPrice L.av P) U hu _ loss hs A hi fun x hx => WithBot.coe_le_coe.mp <|
      lo.trans <| by simpa using hx w₀
  intro B g hx w
  obtain ⟨w', e, he, hf⟩ := hsymm ..
  rw [Lines.act_mul]
  exact (S.val_le_reindex e he fun j x => congrArg ((B j).val.mulVec ·) <| hf ..).trans <| hx w'
end Stage
end OAI.NumberTheory.Beal.Degree
