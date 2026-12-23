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
variable {A : GL n K} {d e}
variable (hv : IsNonarchimedean v) (hs : Sing v A d)
include hv hs in
/--
The diagonal of a triangular representative is majorized (in log-price) by the
singular values. Replace low-price rows with diagonal rows at a price threshold
to witness the left-hand side as a determinant. After an isometric column
change the entries have column bounds giving the right-hand side.
-/
theorem hinge_max (he : TDiag v A e) «u» :
    S i max G sp v F e i G sp v «u» ≤ S i max G sp v F d i G sp v «u» := by
  obtain ⟨«R»,ir,t,td⟩ := he
  let «M»: Matrix ..:= .of μ i j if sp v «u»
      ≤ sp v F e i then M A «R» i j else if i=j then «u» else 0
  obtain ⟨«P»,«Q»,hp,hq,hA⟩ := hs.right hv ir
  rw [← exp_le_exp, ← (by
    rw [(by
    intro σ hn
    apply t σ
    intro j h he
    apply hn j h
    simp only [«M», of_apply, he, ite_eq_right h, ite_self] : Tri «M»).det, map_prod, exp_sum]
    apply Finset.prod_congr rfl
    intro i _
    by_cases hi : sp v «u» ≤ sp v F e i <;>
      simp only [«M», of_apply, hi, ite_true, ite_false, td] <;> grind [exp_sp] : v M.det = exp _),
        exp_sum, ← (by
    rw [det_mul,map_mul,← exp_lcd,hq.inv.lcd_zero hv, exp_zero, mul_one] : v («M» * «Q»⁻¹.val).det =
      v M.det)]
  apply av_det_le v hv
  intro i j
  by_cases hi : sp v «u» ≤ sp v F e i
  let localVal := «P» * dia d
  have heq : M «M» «Q»⁻¹.val i j = localVal i j
  rw [← mul_inv_cancel_right localVal «Q», ← hA]
  simp only [Units.val_mul, Matrix.mul_apply, «M», of_apply, ite_eq_left hi]
  rw [heq, mul_dia, map_mul]
  apply le_trans <| mul_le_of_le_one_left F v.nonneg _ <| hp.1 ..
  simpa  [← exp_sp]
  rw [(by
    simp [Matrix.mul_apply, «M», hi, ite_mul] : M «M» «Q»⁻¹.val i j = «u» * «Q»⁻¹ i j), map_mul]
  apply le_trans <| mul_le_of_le_one_right F v.nonneg _ <| hq.2 ..
  simpa  [← exp_sp]

def energy (v : AbsoluteValue K ℝ) (d : n → Kˣ)  :=
  S j S i 2 * max G sp v F d i G sp v F d j

include hv hs in
/-- Use each midpoint log singular value as a determinant threshold. The two
endpoints pay at least twice the midpoint maximum at every entry, with a
surplus equal to the absolute shift on the diagonal. -/
theorem mid_energy r m : Sing v M F dia r A d → (Q i sp v F m i = sp v F r i / 2) → TDiag v
        M F dia m A e → energy v e + S i |sp v <| m i| ≤ energy v d :=
  by
  intro hr hm he
  let a := m⁻¹ * e
  have ha := he.left m⁻¹
  simp at ha
  let «F» «u» i := max G sp v F a i G sp v «u» + max G sp v F M r a i G sp v «u»
  have low «u» i : 2 * max G sp v F e i G sp v «u» ≤ «F» «u» i ∧
      («u» = e i → «F» «u» i = 2 * max G sp v F e i G sp v «u» + |sp v <| m i|)
  grind [Pi.mul_apply, Pi.inv_apply, sp_mul, sp_inv]
  have high «u» : S i «F» «u» i ≤ S i 2 * max G sp v F d i G sp v «u»
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, two_mul]
  exact add_le_add (hinge_max hv hs ha «u») <| hinge_max hv hr F ha.left r «u»
  unfold energy
  calc
    _ ≤ S j S i «F» F e j i := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro j _
      rw [← le_sub_iff_add_le', ← Finset.sum_sub_distrib]
      apply le_trans _ <| Finset.single_le_sum (by grind)
        <| Finset.mem_univ j
      grind
    _ ≤ S j S i 2 * max G sp v F d i G sp v F e j := Finset.sum_le_sum <| by simp_all
    _ ≤ _ := by
      rw [Finset.sum_comm]
      exact Finset.sum_le_sum μ j _ le_trans (Finset.sum_le_sum μ i _ by grind) <| high _
end hinge

section SAT
variable {«J» K : Type} [Fintype «J»] [Field K]
variable {D : «J» → Type} [Q j Fintype F D j] [Q j DecidableEq F D j]
/--
Sublevel sets of a matrix price. Left multiplication adds the sum
of entry bounds to the threshold. Row scalings preserve the sublevel
at the midpoint whenever both endpoints belong.
-/
structure MatrixPrice v (f : (Q j GL F D j K) → ℝ → Prop)  where
  left A «B» {t } (b: «J» → ℝ): (Q j Size v F A j <| exp <| b j) → f «B» t → f M A «B» (t + S j b j)
  mid A {t } (r m : Q j D j → Kˣ)
      : (R j i sp v G m j i = sp v G r j i / 2) → f A t → f (ν j dia F r j * A j) t → f
          (ν j dia F m j * A j) t

variable {v : AbsoluteValue K ℝ} {f : (Q j GL F D j K) → ℝ → Prop} {t}
theorem MatrixPrice.iso (hf : MatrixPrice v f) A «B» (ha : Q j Iso v <| A j) :
    f «B» t → f M A «B» t := by
  simpa using hf.left A «B»  G Function.const _ 0 ν j exp_zero ▸ (ha j).1

def total (v : AbsoluteValue K ℝ) (d : Q j D j → Kˣ)  := S j energy v F d j

/-- Quantitative span in dual form: a test on the given matrices controls
the test on every matrix unit. `loss` is a log-price additive loss. -/
def SpanTest {n Γ : Type} [Fintype n] [DecidableEq n] (v : AbsoluteValue K ℝ)
    (U : Γ → GL n K) (loss : ℝ)  :=
  ∀ (x : n → n → K) b,
    (Q g v (S i S j x i j * U g i j) ≤ exp b) →
    R i j v G x i j ≤ exp B b loss

theorem inv_of_span {n Γ } [Fintype n] [DecidableEq n] [Nonempty n]
    (hv : IsNonarchimedean v) {U : Γ → GL n K} {loss }
    (hs : SpanTest v U loss) «B» b (h : Q g Size v («B» * U g * «B»⁻¹) <| exp b) :
    Size v «B»⁻¹ <| exp <| b + loss - lcd v «B» / Fintype.card n := by
  obtain ⟨⟨j,i⟩,_,hm⟩ := Finset.exists_max_image Finset.univ
    (fun p : n × n => v <| «B» p.1 p.2) Finset.univ_nonempty
  intro «k» l
  rw [exp_sub, le_div_iff₀' <| exp_pos _]
  apply X mul_le_mul_of_nonneg_right (by
    have hn : Fintype.card n ≠ 0 := Fintype.card_ne_zero
    apply le_of_pow_le_pow_left₀ hn <| v.nonneg _
    rw [← exp_nat_mul, mul_div_cancel₀ _ <| Nat.cast_ne_zero.mpr hn]
    exact (by
    intro
    simp_all : Size v «B» <| v <| «B» j i).det_le hv) F v.nonneg _ trans
  rw [← map_mul]
  apply hs _ b _ i «k»
  intro g
  refine le_trans X congrArg v J le <| h g j l
  simp [mul_assoc, Units.val_mul, Matrix.mul_apply, Finset.mul_sum, mul_comm, mul_left_comm]

open Filter Topology
theorem det_bound [Q j Nonempty <| D j]
    (hv : IsNonarchimedean v) (ho : Function.Surjective <| sp v) (hf : MatrixPrice v f)
    {Γ } (U : Γ → Q j GL _ K)
    (hu : R g j Iso v <| U g j) (hi : R «B» g f «B» t → f M «B» F U g t)
    (loss : «J» → ℝ) (hs : Q j SpanTest v (U · j) <| loss j)
    A (hA : f A t) {r } (hr : Q x f 1 x → r ≤ x) :
    r + S j (lcd v F A j / Fintype.card F D j - loss j) ≤ t := by
  have auxLemma (hv : IsNonarchimedean v) (ho : Function.Surjective <| sp v)
    (hf : MatrixPrice v f) A (hA : f A t) {δ } : OVal δ → E «B» f «B» t ∧ (Q j lcd v F «B» j = lcd v
        F A j) ∧
      Q U (Q j Iso v <| U j) → f M «B» U t →
      Q j Size v («B» j * U j * («B» j)⁻¹) <| exp <| 2 * δ
  intro hδ
  obtain ⟨«B»,d,hBA,hBl,hBd,hmin⟩ : ∃ «B» d, f «B» t ∧ (Q j lcd v F «B» j = lcd v F A j) ∧
    (Q j Sing v F «B» j <| d j) ∧
    R «C» e f «C» t → (Q j lcd v F «C» j = lcd v F «B» j) →
      (Q j Sing v F «C» j <| e j) → total v d ≤ total v e + δ
  let «S»  := {x | ∃ «B» d, f «B» t ∧ (Q j lcd v F «B» j = lcd v F A j) ∧
    (Q j Sing v F «B» j <| d j) ∧ x = total v d}
  have hb : BddBelow «S»
  use S j ∑ _i : D j, 2 * lcd v F A j
  rintro _ ⟨«B», d, _, h, hs, rfl⟩
  refine Finset.sum_le_sum μ j _ Finset.sum_le_sum μ i _ J
  rw [← h, ← hs j |>.sum hv, Finset.mul_sum]
  grind [Finset.sum_le_sum]
  obtain ⟨_,⟨«B»,d,hf,hl,hd,rfl⟩,h⟩ := exists_lt_of_csInf_lt (by
    choose d hd using (exists_sing hv <| A ·)
    exact ⟨_,A,d,hA,by simp,hd,rfl⟩ : S.Nonempty) <| lt_add_of_pos_right _ hδ
  use «B», d, hf, hl, hd
  intro «C» e hc hl' he
  exact h.le.trans <| add_le_add_left (csInf_le hb <| by grind) _
  use «B», hBA, hBl
  intro U hu hu'
  choose r hr using ν j exists_sing hv <| «B» j * U j * («B» j)⁻¹
  choose «P» «Q» hp hq heq using hr
  choose m hm using μ j i ho _
  let «C» j := dia F m j * («Q» j * «B» j)
  have hr j : Sing .. := ⟨_,_,hp j,hq j,heq j⟩
  have endpoint j : dia F r j * («Q» j * «B» j) = («P» j)⁻¹ * («B» j * U j)
  rw [eq_inv_mul_iff_mul_eq, ← mul_assoc, ← mul_assoc, ← heq, inv_mul_cancel_right]
  have hc  := by
    apply hf.mid _ r m hm <| hf.iso «Q» «B» hq hBA
    rw [show (dia _ * M «Q» «B» ·) = «P»⁻¹ * M «B» U from funext endpoint]
    exact hf.iso _ _ (hp · |>.inv) hu'
  have hcl j : lcd v F «C» j = lcd v F «B» j
  simp [«C», lcd_mul, lcd_dia, hm, ← Finset.sum_div, hr j |>.sum hv, lcd_inv,
    hu j |>.lcd_zero hv, hq j |>.lcd_zero hv]
  choose e he het using (exists_sing_tri hv <| «C» ·)
  let Dm j := S i |sp v <| m j i|
  intro j
  apply hr j |>.size hv
  intro i
  rw [← div_le_iff₀' <| by norm_num, ← hm ..]
  exact le_abs_self _ |>.trans <| X Finset.single_le_sum (by simp) F Finset.mem_univ i trans
      <| Finset.single_le_sum
      μ _ _ by positivity F Finset.mem_univ j |>.trans <| le_of_add_le_add_left <| (by
    rw [total, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j _
    apply mid_energy hv (hBd j |>.left hv <| hq j) _ _ _ F hm j <| het j
    simpa  [endpoint] using (hBd j |>.right hv <| hu j).left hv V hp j inv : total .. + S j Dm j ≤
      total ..).trans <| hmin «C» e hc hcl he
  let fees δ j := 2*δ + loss j - lcd v F A j / Fintype.card F D j
  let bound δ := t + S j fees δ j
  have pos δ (hδ : OVal δ) : r ≤ bound δ
  obtain ⟨«B»,hBA,hBl,hconj⟩ := auxLemma hv ho hf A hA hδ
  apply hr
  rw [← inv_mul_cancel «B»]
  apply hf.left _ _ _ _ hBA
  intro j
  unfold fees
  rw [← hBl]
  apply inv_of_span hv <| hs j
  simp_all
  have atZero  := ge_of_tendsto ((by fun_prop : Continuous bound).tendsto 0 |>.mono_left
    nhdsWithin_le_nhds : Tendsto bound (𝓝[>] 0) _) <| eventually_nhdsWithin_of_forall pos
  grind [le_sub_iff_add_le, sub_eq_add_neg, Finset.sum_neg_distrib, mul_zero, zero_add, neg_sub]
end SAT
end

open Cone Real Matrix OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor
structure Stage (L : PriceModel) («X» «J» : Type) where
  c : Fam L.K «X»
  h : «J» → Plane

variable {L «X» «J»} {D «E» : «J» → Type}
abbrev Lines (L : PriceModel) («X» : Type) {«J» : Type} (D : «J» → Type) := Q j «X» → D j → L.K
def Lines.act [Q j Fintype <| D j] [Q j DecidableEq <| D j] : Lines L «X» D → (Q j GL F D j L.K) →
    Lines L «X» D :=
  fun f A j x => V A j val *ᵥ f j x

section
variable [Q j Fintype F D j] [Q j DecidableEq F D j] (f : Lines L «X» D)
@[simp] theorem Lines.act_one : f.act 1 = f := by funext ; simp [act]
theorem Lines.act_mul A «B» : f.act M A «B» = V f.act «B» act A := by
  funext
  simp [act]

theorem Lines.act_dia (r : Q j D j → L.Kˣ) j x «k» :
    f.act (dia <| r ·) j x «k» = r j «k» * f j x «k» := by simp [act, dia, mulVec_diagonal]
end

namespace Stage
variable [Fintype «J»] («S» : Stage L «X» «J»)
section basic
variable [Q j Finite F D j]
section
variable (f : Lines L «X» D)
abbrev fam :=
  S.c.tmul <| Fam.tpi ν j Fam.atom F S.h j μ «k» x f j x «k»
def val := L.price.val V S.fam f lay V S.fam f total
end
variable [Finite «X»] {f : Lines L «X» D}
theorem val_scale (f g : Lines L «X» D) (a : «J» → L.K) (ha : Q j a j ≠ 0)
    (he : ∀ j x «k», g j x «k» = a j * f j x «k») : S.val g = S.val f + ↑(S j log w L.av a j) := by
  let := Fintype.ofFinite «X»
  rw [val, (by
    funext
    simp_all [Fam.total_apply, Fam.tmul, Fam.tpi, Fam.atom, Finset.prod_mul_distrib,
        Finset.mul_sum, mul_left_comm] : V S.fam g total
      = (∏ j, a j) • V S.fam f total), FlexPrice.val_smul, add_comm]
  congr
  rw [map_prod, logBot_prod, WithBot.coe_sum]
  apply Finset.sum_congr rfl
  intro j _
  apply logBot_of_ne_zero
  simp_all

theorem val_eq_ord [Nonempty «X»] («M» : «J» → Leg ..) {b } (hc : b.Gen S.c) (hb : b.Sep)
    (hf : Q j «M» j |>.Gen μ «k» x f j x «k») :
    S.val f = ↑(b + S j V «M» j atSite F S.h j).ord:= Proof.val_ord (hc.add
        <| Body.gen_sum ν j hf j |>.atSite _) <| hb.add_right _

-- Adapts (modified) `Leg.Gen.sim` to legs without unit.
theorem val_mono [Q j Finite <| «E» j] {g : Lines L «X» «E»} (h : R j «k» (f j · «k») ∈
      Submodule.span L.int (Set.range μ i x g j x i)) :
    S.val f ≤ S.val g := by
  refine Proof.val_le_of_sim <| Fam.sim_refl S.c |>.tmul <| Fam.Sim.tpi ν j J
  let := Fintype.ofFinite <| «E» j
  choose a ha using ν «k» Submodule.mem_span_range_iff_exists_fun _ |>.mp <| h j «k»
  refine Fam.sim_iff.mpr ⟨ν p a p.2 p.1, Layout.At.pure (s := S.h j) J, J⟩
  intro ; simp_all
  intro x «k»
  apply congrFun V ha «k» symm x |>.trans
  simp
  exact Finset.sum_congr rfl μ _ _ mul_comm ..

theorem val_le_ord [Nonempty «X»] («M»: «J» → Leg ..) {b}: b.Gen S.c → b.Sep → (R j «k»
    (f j · «k») ∈ V «M» j space) → S.val f ≤ ↑(b + S j V «M» j atSite F S.h j).ord :=
  by
  intro hc hb hf
  choose n g hg using («M» · |>.exists_gen)
  exact S.val_eq_ord  «M» hc hb hg ▸ S.val_mono μ j «k» hg j |>.symm.le <| hf ..

theorem val_le_reindex {g } (e : Equiv.Perm «X») : V S.c.comap e Sim L.int S.c → (R j x f j x = g j
    F e x) → S.val f ≤ S.val g :=
  by
  intro hc hf
  have hs : S.fam g |>.comap e |>.Sim L.int <| S.fam f
  rw [show f = μ j x g j <| e x from by grind]
  exact hc.tmul <| Fam.sim_refl <| Fam.tpi ν j Fam.atom _ μ «k» x g j F e x «k»
  rw [val, val, ← (by
    let := Fintype.ofFinite «X»
    funext
    rw [Fam.total_apply, Fam.total_apply]
    exact Fintype.sum_equiv e _ _ k rfl : (S.fam g |>.comap e).total = V S.fam g total)]
  exact Proof.val_le_of_sim hs
end basic

section proj
variable [Finite «X»] [Q j Finite F D j]
variable {A : Type} [Fintype A] [DecidableEq A] [Nonempty A]
/-- Find a high-priced block among those indexed by the per-line labels. -/
theorem proj {s : Finset Plane} (hs : s.Nonempty) (hc : S.c.lay.supp ⊆ s) (hh : Q j S.h j ∈ s)
    (label : Q j D j → A) f :
    ∃ d : «J» → A, S.val f ≤
      S.val (names j x «k» if label j «k» = d j then f j x «k» else 0) +
      ↑ M F Flat.width s w log Nat.card («J» → A) := by
  classical
  have hL : (S.fam f).lay.supp ⊆ s
  refine Layout.supp_prod .. |>.trans <| Set.union_subset hc J
  refine Layout.supp_pi .. |>.trans <| Set.iUnion_subset ν j J
  apply Layout.supp_atom .. |>.trans
  grind
  let «F» (d : «J» → A)  := names j x «k» if label j «k» = d j then f j x «k» else 0
  rw [Nat.card_eq_fintype_card, val, ← (by
    let := Fintype.ofFinite «X»
    funext p
    apply Finset.sum_apply .. |>.trans
    simp only [Fam.total_apply, Fam.tmul, Fam.tpi, Fam.atom, «F»]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    simp [← Finset.mul_sum, ← Fintype.prod_sum
      μ j a if label j F p.2 j = a then f j x <| p.2 j else 0] : S d V S.fam F «F» d total =
        V S.fam f total)]
  apply L.price.exists_term <;> assumption
end proj

variable [Finite «X»] [Q j Fintype F D j] [Q j DecidableEq F D j]

theorem val_half {Y } [Finite Y] «M» («T» d₀ d₁: Y → L.K) : M.Pure d₀ → M.Pure d₁ → (Q y d₀ y ≠ 0) →
    (Q y d₁ y ≠ 0) → (Q y log w L.av d₀ y + log w L.av d₁ y = 0) → L.price.val «M» «T» ≤ max
    G L.price.val «M» M «T» d₀ G L.price.val «M» M «T» d₁ :=
  by
  intro h₀ h₁ n₀ n₁ hn
  by_cases h : «T» = 0
  simp_all
  obtain ⟨y,hy⟩ := Function.ne_iff.mp h
  rw [L.price.val_eq_real _ h,
    L.price.val_eq_real _ <| Function.ne_iff.mpr mk y by simp_all,
    L.price.val_eq_real _ <| Function.ne_iff.mpr mk y by simp_all,
    ← WithBot.coe_max, WithBot.coe_le_coe]
  have «k» := L.core.diag (M.map ν a (a,a)) «T» d₀ d₁
    (t := 1/2) (by norm_num) F h₀.map _ F h₁.map _ n₀ n₁
    ν y by linear_combination hn y / 2
  simp  [← Layout.map_comp, Function.comp_def, ← add_smul,
    sub_add_cancel, one_smul, show M.map (·) = «M» from M.map_id] at «k»
  grind

theorem val_mid_aux f (r s : Q j D j → L.Kˣ)
    (hn : R j i sp L.av G r j i + sp L.av G s j i = 0) :
    S.val f ≤ max (S.val <| f.act (dia <| r ·)) (S.val <| f.act (dia <| s ·)) := by
  let d (t : Q j D j → L.Kˣ) (p : S.fam f |>.idx) := ∏ j, T G t j F p.2 j L.K
  have pure t : S.fam f |>.lay.Pure <| d t :=
    Layout.pure_prod μ j _ Layout.At.pure (s := S.h j) names p q h by simp_all
  have ne t p : d t p ≠ 0
  apply Finset.prod_ne_zero_iff.mpr
  simp
  have e t : (S.fam <| f.act (dia <| t ·)).total = V S.fam f total * d t
  let := Fintype.ofFinite «X»
  funext
  simp [Fam.total_apply, Fam.tmul, Fam.tpi, Fam.atom, d, Lines.act_dia, Finset.prod_mul_distrib,
      Finset.sum_mul,
    mul_assoc, mul_comm]
  unfold val
  rw [e, e]
  apply val_half _ _ _ _ F pure r F pure s F ne r <| ne s
  intro
  rw [map_prod, map_prod, log_prod, log_prod, ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero μ j _ hn ..
  all_goals simp

theorem val_mid f (r m : Q j D j → L.Kˣ)
    (hm : R j i sp L.av G m j i = sp L.av G r j i / 2) :
    S.val (f.act (dia <| m ·)) ≤
      max F S.val f (S.val <| f.act (dia <| r ·)) := by
  have h := S.val_mid_aux (f.act (dia <| m ·)) m⁻¹ (r*m⁻¹) <| by
    intro j i
    simp  [Pi.inv_apply, Pi.mul_apply, sp_inv, sp_mul, hm]
    ring
  rw [← Lines.act_mul, ← Lines.act_mul, show (ν j dia _) * (ν j dia _) = 1 by
        funext; simp,
      show (ν j dia _) * (ν j dia _) = (dia <| r ·) by
        funext; simp,
      Lines.act_one] at h
  assumption

variable {«W» : Type} (f : «W» → Lines L «X» D)
/--
Determinant price inequality with exact equivariance of a *set*
of tensors. Use their common sublevel sets directly.
-/
theorem det [Q j Nonempty <| D j] {Γ } (U : Γ → Q j GL _ L.K)
    (hu : R g j Iso L.av <| U g j)
    (hsymm : R «w» g E w' ∃ e : Equiv.Perm «X»,
      V S.c.comap e Sim L.int S.c ∧ R j x V f «w» act F U g j x = f w' j F e x)
    (loss : «J» → ℝ) (hs : Q j SpanTest L.av (U · j) <| loss j)
    A w₀ {r t : ℝ} : ↑r ≤ S.val F f w₀ → (Q «w» S.val (f «w» |>.act A) ≤ ↑t) → r + S j (lcd L.av
        F A j / Fintype.card F D j - loss j) ≤ t :=
  by
  intro lo hi
  let «P» A (x : ℝ) := Q «w» S.val (f «w» |>.act A) ≤ ↑x
  apply det_bound L.core.ultra G sp_surjective L.av L.core.onto (by
    constructor
    intro A «B» x b hb hx «w»
    rw [Lines.act_mul]
    have hLocal : S.val (f «w» |>.act «B» |>.act A) ≤ S.val (f «w» |>.act «B») + ↑(S j b j)
    choose a ha using (L.core.onto _ <| exp_pos <| b ·)
    have n j : a j ≠ 0
    apply L.av.pos_iff.mp
    rw [ha]; exact exp_pos _
    have e:= S.val_scale (f «w» |>.act «B») (names j x «k» a j * (f «w» |>.act «B») j x «k») a n
        <| by grind
    simp_rw [ha, log_exp] at e
    rw [← e]
    apply S.val_mono
    intro j «k»
    have hi i : A j «k» i / a j ∈ L.int
    simpa  [L.core.mem_int, ha, div_le_one <| exp_pos _] using hb ..
    apply Submodule.mem_span_range_iff_exists_fun _ |>.mpr
    use (⟨_,hi ·⟩)
    funext
    rw [Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    change A j «k» i / a j * M F a j _ = _
    grind
    exact hLocal.trans <| add_le_add F hx «w» le_rfl
    intro «B» x r m hm hx hy «w»
    change S.val (f «w» |>.act <| (dia <| m ·) * «B») ≤ _
    rw [Lines.act_mul]
    refine S.val_mid _ r m hm |>.trans <| max_le F hx «w» J
    rw [← Lines.act_mul]
    exact hy «w» : MatrixPrice L.av «P») U hu _ loss hs A hi μ x hx WithBot.coe_le_coe.mp <|
      lo.trans <| by simpa using hx w₀
  intro «B» g hx «w»
  obtain ⟨w', e, he, hf⟩ := hsymm ..
  rw [Lines.act_mul]
  exact (S.val_le_reindex e he μ j x congrArg («B» j |>.val.mulVec ·) <| hf ..).trans <| hx w'
