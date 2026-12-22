module -- Revised for ShortFLT9, adapted from OpenAI.

public import OAI.NumberTheory.Transcendence.Tensor.Diagonal.PatchPolygon

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Filter.AtTopBot.Tendsto
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.Positivity.Basic
import OAI.Arithmetic

/-!
# Uncrossing polygons

Given a polygon that fails fat-noncrossing, we extract the two
fat strands. They are on the diagonals of a square of sites.
Then, for each term of a crossing replacement, we can install
the new strands along sides of the square and update the states
and weight kernel. This gives a new polygon of strictly lower
energy. Load does not increase at any site, though weight and
state bounds might deteriorate.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch

open Crossing

/-- Four sites in increasing order. -/
structure Quad (N : ℕ) where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  ab : a < b
  bc : b < c
  cd : c < d
  bound : d < N

variable {N w s k : ℕ}

namespace Quad
variable (q : Quad N)

def e13 : Edge N := ⟨q.a, q.c, (q.ab.trans q.bc).le, q.cd.trans q.bound⟩
def e24 : Edge N := ⟨q.b, q.d, (q.bc.trans q.cd).le, q.bound⟩

def e12 : Edge N := ⟨q.a, q.b, q.ab.le, q.bc.trans (q.cd.trans q.bound)⟩
def e34 : Edge N := ⟨q.c, q.d, q.cd.le, q.bound⟩
def e23 : Edge N := ⟨q.b, q.c, q.bc.le, q.cd.trans q.bound⟩
def e14 : Edge N := ⟨q.a, q.d, (q.ab.trans (q.bc.trans q.cd)).le, q.bound⟩

def cross (f : Edge N → ℕ) := f q.e13 + f q.e24
def horiz (f : Edge N → ℕ) := f q.e12 + f q.e34
def vert (f : Edge N → ℕ) := f q.e23 + f q.e14

private lemma potential_cast (e : Edge N) :
    (potential e : ℤ) = (e.tgt - (e.src:ℤ)) * (N - (e.tgt - (e.src:ℤ))) := by
  rw [potential, Nat.cast_mul, Nat.cast_sub ((Nat.sub_le ..).trans e.lt.le), Nat.cast_sub e.le]

/-- Strict uncrossing inequalities. -/
lemma drop {u v : ℕ} (h : u+v ≤ k) :
    (u*q.horiz potential + v*q.vert potential) + k ≤ k*q.cross potential := by
  -- Crossing minus horizontal equals twice the product of the two gaps
  -- between the horizontal edges, with the second gap wrapping around N.
  have gap {i j : ℕ} (h : i < j) : 0 < (j:ℤ) - i := sub_pos.mpr (Int.ofNat_lt.mpr h)
  have wrap : 0 < (N:ℤ) - (q.d - (q.a:ℤ)) :=
    sub_pos.mpr ((sub_le_self _ (Int.natCast_nonneg _)).trans_lt (Int.ofNat_lt.mpr q.bound))
  have horiz : q.horiz potential < q.cross potential := by
    rw [← Int.ofNat_lt]
    simp only [Quad.horiz, cross, Nat.cast_add, potential_cast, e12, e34, e13, e24]
    linarith_grobner only [mul_pos (gap q.bc) wrap]
  have vert : q.vert potential < q.cross potential := by
    rw [← Int.ofNat_lt]
    simp only [Quad.vert, cross, Nat.cast_add, potential_cast, e23, e14, e13, e24]
    linarith_grobner only [mul_pos (gap q.ab) (gap q.cd)]
  -- Each resolved strand saves at least one unit, as does every unused strand.
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [← add_assoc, add_add_add_comm (u * _) _ u v, add_mul, add_mul u,
    ← Nat.mul_succ, ← Nat.mul_succ]
  exact Nat.add_le_add
    (Nat.add_le_add (Nat.mul_le_mul_left u horiz) (Nat.mul_le_mul_left v vert))
    (Nat.le_mul_of_pos_right _ (Nat.zero_lt_of_lt horiz))

end Quad

namespace Polygon

variable {P : Polygon N w s}

structure Spot (P : Polygon N w s) (k : ℕ) where
  q : Quad N
  a : P.All.el → Label k
  b : P.All.el → Label k
  c : P.All.el → Label k
  d : P.All.el → Label k
  la : Local q.a a
  lb : Local q.b b
  lc : Local q.c c
  ld : Local q.d d
  core : Web N P.All
  ok (z) : P.web.Ok z ↔ core.Ok z ∧ a z = c z ∧ b z = d z
  cost (f) : P.web.cost f = core.cost f + k * q.cross f

theorem spot (h : ¬ Noncrossing (P.web.Fat k)) : Nonempty (P.Spot k) := by
  by_contra none
  apply h
  rintro _ _ _ _ ab bc cd ⟨e,rfl,rfl,he⟩ ⟨p,rfl,rfl,hp⟩
  apply none
  obtain ⟨a,c,W,la,lc,dW,diag₁⟩ := P.web.split he
  have hwp : k ≤ W.d p := by rwa [dW p (fun e => ab.ne (congrArg _ e.symm))]
  obtain ⟨b,d,V,lb,ld,_,diag₂⟩ := W.split hwp
  refine ⟨⟨⟨_,_,_,_,ab,bc,cd,p.lt⟩, a,b,c,d,la,lb,lc,ld,V,fun z => ?_,fun f => ?_⟩⟩
  · rw [diag₁.1,diag₂.1,and_assoc,@and_comm (b z = d z)]
  · rw [diag₁.2,diag₂.2,Quad.cross]
    change _ = _ + k * (f e + f p)
    rw [add_assoc, mul_add, add_comm (k * f p)]

namespace Spot
variable (spt : P.Spot k)

open Classical in
def kernel (z : P.All.el) : ℤ := if spt.core.Ok z then P.g z else 0

def test (z : P.All.el) : ℤ :=
  if spt.a z = spt.c z ∧ spt.b z = spt.d z then 1 else 0

theorem eval_test (x : Bdy w s) : P.eval x = ∑ y : P.Ω.el, spt.kernel (x,y) * spt.test (x,y) := by
  classical
  unfold eval
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [kernel, test, mul_ite, mul_one, mul_zero, ← ite_and]
  exact if_congr ((spt.ok (x,y)).trans and_comm) rfl rfl

def resolved (t : Term k) (z : P.All.el) : ℤ := t.contract (spt.a z) (spt.b z) (spt.c z) (spt.d z)

/-! Auxiliary endpoint states, in square order. -/

variable (t : Term k)

abbrev Color := Label t.u × Label t.v
abbrev Tuple := Color t × Color t × Color t × Color t

def aux : Space :=
  (Space.atom (Color t) spt.q.a).prod
    ((Space.atom (Color t) spt.q.b).prod
      ((Space.atom (Color t) spt.q.c).prod (Space.atom (Color t) spt.q.d)))

/-- Constraints on new strands. -/
abbrev linked (r : Tuple t) : Prop :=
  r.1.1 = r.2.1.1 ∧ r.2.2.1.1 = r.2.2.2.1 ∧
  r.2.1.2 = r.2.2.1.2 ∧ r.1.2 = r.2.2.2.2

def weight (z : P.All.el) (r : Tuple t) : ℤ :=
  t.t₁ (spt.a z) r.1.1 r.1.2 *
  t.t₂ (spt.b z) r.2.1.1 r.2.1.2 *
  t.t₃ (spt.c z) r.2.2.1.1 r.2.2.1.2 *
  t.t₄ (spt.d z) r.2.2.2.1 r.2.2.2.2

open Classical in
theorem contract (z : P.All.el) :
    spt.resolved t z = ∑ r, if linked t r then spt.weight t z r else 0 := by
  -- Choose one label per wire. Each label is copied to its two endpoints,
  -- and the linked tuples are exactly the image of this duplication map.
  let pack : Label t.u × Label t.u × Label t.v × Label t.v → Tuple t :=
    fun ⟨i,j,a,b⟩ => ((i,b),(i,a),(j,a),(j,b))
  let read (r : Tuple t) := (r.1.1, r.2.2.1.1, r.2.1.2, r.1.2)
  have left : Function.LeftInverse read pack := fun _ => rfl
  have right (r : Tuple t) (h : linked t r) : pack (read r) = r := by
    exact Prod.ext rfl (Prod.ext (Prod.ext h.1 rfl)
      (Prod.ext (Prod.ext rfl h.2.2.1) (Prod.ext h.2.1 h.2.2.2)))
  calc
    _ = ∑ y, spt.weight t z (pack y) := by
      simp only [Fintype.sum_prod_type]
      rfl
    _ = _ := Fintype.sum_of_injective pack left.injective _ _
      (fun r hr => ite_eq_right fun h => hr ⟨read r, right r h⟩)
      (fun _ => (ite_eq_left ⟨rfl,rfl,rfl,rfl⟩).symm)

theorem weight_bound (z : P.All.el) (r : Tuple t) : |spt.weight t z r| ≤ 1 := by
  have mul {a b : ℤ} (h : |a| ≤ 1) (g : |b| ≤ 1) : |a*b| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) g).trans h
  exact mul (mul (mul (t.bound₁ ..) (t.bound₂ ..)) (t.bound₃ ..)) (t.bound₄ ..)

/-! ## The new polygon  -/

abbrev AuxΩ := P.Ω.prod (spt.aux t)
abbrev New := Joint w s (spt.AuxΩ t)

def fst (z : (spt.New t).el) : P.All.el := (z.1,z.2.1)
def snd (z : (spt.New t).el) : Tuple t := z.2.2

lemma lift {i : ℕ} {α : Type} {f : P.All.el → α} (h : Local i f) :
    Local i (fun z => f (spt.fst t z)) := fun S x y => h S (spt.fst t x) (spt.fst t y)

theorem aux_local :
    Local spt.q.a (fun z => (spt.snd t z).1) ∧
    Local spt.q.b (fun z => (spt.snd t z).2.1) ∧
    Local spt.q.c (fun z => (spt.snd t z).2.2.1) ∧
    Local spt.q.d (fun z => (spt.snd t z).2.2.2) :=
  ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

def newKernel (z : (spt.New t).el) : ℤ :=
  P.g (spt.fst t z) * spt.weight t (spt.fst t z) (spt.snd t z)

theorem sep : Separable (spt.newKernel t) := by
  obtain ⟨ha,hb,hc,hd⟩ := spt.aux_local t
  have a := (((spt.lift t spt.la).pair ha).post (fun r => t.t₁ r.1 r.2.1 r.2.2)).separable
  have b := (((spt.lift t spt.lb).pair hb).post (fun r => t.t₂ r.1 r.2.1 r.2.2)).separable
  have c := (((spt.lift t spt.lc).pair hc).post (fun r => t.t₃ r.1 r.2.1 r.2.2)).separable
  have d := (((spt.lift t spt.ld).pair hd).post (fun r => t.t₄ r.1 r.2.1 r.2.2)).separable
  have hg : Separable (fun z => P.g (spt.fst t z)) :=
    fun S x y => P.sep S (spt.fst t x) (spt.fst t y)
  exact hg.mul (((a.mul b).mul c).mul d)

theorem new_web :
    ∃ W : Web N (spt.New t),
      (∀ z, W.Ok z ↔ spt.core.Ok (spt.fst t z) ∧ linked t (spt.snd t z)) ∧
      (∀ f, W.cost f =
        spt.core.cost f + (t.u * spt.q.horiz f + t.v * spt.q.vert f)) := by
  obtain ⟨ha,hb,hc,hd⟩ := spt.aux_local t
  let W : Web N (spt.New t) := ⟨fun e =>
    let d := spt.core.strand e
    ⟨d.d, _, _, spt.lift t d.la, spt.lift t d.lb⟩⟩
  obtain ⟨W₁,h₁⟩ := W.add (e := spt.q.e12) ⟨t.u, _, _, ha.post Prod.fst, hb.post Prod.fst⟩
  obtain ⟨W₂,h₂⟩ := W₁.add (e := spt.q.e34) ⟨t.u, _, _, hc.post Prod.fst, hd.post Prod.fst⟩
  obtain ⟨W₃,h₃⟩ := W₂.add (e := spt.q.e23) ⟨t.v, _, _, hb.post Prod.snd, hc.post Prod.snd⟩
  obtain ⟨W₄,h₄⟩ := W₃.add (e := spt.q.e14) ⟨t.v, _, _, ha.post Prod.snd, hd.post Prod.snd⟩
  refine ⟨W₄, fun z => ?_, fun f => ?_⟩
  · simp only [h₄.1,h₃.1,h₂.1,h₁.1,and_assoc]
    rfl
  · simp only [h₄.2,h₃.2,h₂.2,h₁.2,Quad.horiz,Quad.vert,mul_add,add_assoc]
    rfl

/-- Polygon after installing one term of the crossing resolution. -/
theorem child {C : ℕ} (hk : k ≤ w) (hP : P.Small C) :
    ∃ Q : Polygon N w s,
      Q.Small (C + 4) ∧ Q.energy + k ≤ P.energy ∧
      ∀ x, Q.eval x =
        ∑ y : P.Ω.el, spt.kernel (x,y) * spt.resolved t (x,y) := by
  classical
  obtain ⟨W,ok,cost⟩ := spt.new_web t
  let Q : Polygon N w s := ⟨_, W, _, spt.sep t⟩
  refine ⟨Q, ⟨?_, ?_, ?_⟩, ?_, fun x => ?_⟩
  · change Fintype.card (P.Ω.el × Tuple t) ≤ _
    rw [Fintype.card_prod]
    refine (Nat.mul_le_mul_right _ hP.card).trans ?_
    simp only [Tuple, Color, Label, Fintype.card_prod, Fintype.card_fin, ← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    rw [add_mul]
    apply Nat.add_le_add_left
    -- Four endpoint states, each using at most w bits.
    simpa only [show (4:ℕ) = 1+(1+(1+1)) by decide, add_mul, one_mul] using
      Nat.mul_le_mul_left 4 (t.width.trans hk)
  · intro z
    change |spt.newKernel t z| ≤ _
    rw [newKernel, abs_mul]
    refine (mul_le_of_le_one_right (abs_nonneg _) (spt.weight_bound t _ _)).trans
      ((hP.weight _).trans (pow_le_pow_right₀ (by decide)
        (Nat.mul_le_mul_right _ (Nat.le_add_right C 4))))
  · intro i
    change W.cost _ ≤ _
    refine le_trans ?_ (hP.load i)
    -- Re-pairing the same four endpoints preserves every incidence count.
    have hor : spt.q.horiz (inc i) = spt.q.cross (inc i) := by
      simp only [Quad.horiz, Quad.cross, inc, Quad.e12, Quad.e34, Quad.e13, Quad.e24]
      exact add_add_add_comm ..
    have vert : spt.q.vert (inc i) = spt.q.cross (inc i) := by
      simp only [Quad.vert, Quad.cross, inc, Quad.e23, Quad.e14, Quad.e13, Quad.e24]
      rw [add_add_add_comm]
      conv_lhs => lhs; rw [add_comm]
      exact add_add_add_comm ..
    rw [cost, spt.cost, hor, vert, ← add_mul]
    exact add_le_add le_rfl (Nat.mul_le_mul_right _ t.width)
  · change W.cost _ + k ≤ P.web.cost _
    simpa only [cost, spt.cost, add_assoc] using add_le_add le_rfl (spt.q.drop t.width)
  · change (∑ p : P.Ω.el × Tuple t,
      if W.Ok (x,p) then P.g (x,p.1) * spt.weight t (x,p.1) p.2 else 0) = _
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    erw [spt.contract t (x,y), Finset.mul_sum]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    simp only [kernel, ite_mul, zero_mul]
    simp only [mul_ite, mul_zero, ← ite_and]
    exact if_congr (ok (x,y,r)) rfl rfl

end Spot
end Polygon

/-! ## Propagating integer tests through a patch

Uncross one pair of wires at a time. The height of each polygon in
the resulting family is independent of the size of the tests. -/

open Filter

theorem tendsto_div_const (D : ℕ) (hD : 0 < D) : Tendsto (fun w : ℕ => w/D) atTop atTop :=
  tendsto_atTop.2 fun n =>
    (eventually_ge_atTop (n*D)).mono (fun _ h => (Nat.le_div_iff_mul_le hD).mpr h)

theorem eventually_exp (a b D : ℕ) (hD : 0 < D) : ∀ᶠ w : ℕ in atTop, a*w+b ≤ 2^(w/D) := by
  let d := D*2
  have hd : 0 < d := Nat.mul_pos hD (by decide)
  filter_upwards [(tendsto_div_const d hd).eventually
    (eventually_ge_atTop (a*d+b))] with w h
  let n := w/d
  change a*d+b ≤ n at h
  have hw : w ≤ d*(n+1) := by
    rw [mul_comm,add_mul,one_mul]
    exact (Nat.lt_div_mul_add hd).le
  calc
    a*w+b ≤ a*(d*(n+1))+b*(n+1) :=
      add_le_add (Nat.mul_le_mul_left _ hw) (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
    _ ≤ 2^n * 2^n := by
      rw [← mul_assoc, ← add_mul]
      exact Nat.mul_le_mul (h.trans Nat.lt_two_pow_self.le) Nat.lt_two_pow_self
    _ ≤ _ := by
      rw [← pow_add]
      refine Nat.pow_le_pow_right (by decide) ?_
      rw [show n = w/D/2 from (Nat.div_div_eq_div_mul ..).symm, ← two_mul]
      exact Nat.mul_div_le ..

theorem div_lower (w D : ℕ) (hD : 0 < D) (hw : D ≤ w) : w ≤ (2*D)*(w/D) := by
  rw [mul_assoc,mul_comm D]
  rw [two_mul]
  exact (Nat.lt_div_mul_add (a := w) hD).le.trans
    (Nat.add_le_add_left (Nat.le_mul_of_pos_left _ (Nat.div_pos hw hD)) _)

namespace Polygon

variable {N w s k C B : ℕ}

def Spans (P : Polygon N w s) (A d B : ℕ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (t : I → Bdy w s → ℤ),
    Fintype.card I ≤ 2^d ∧
    (∀ i, Thin (t i) (100*w) (List.ofFn id)) ∧
    (∀ i x, |t i x| ≤ 2^(B*w)) ∧
    ∀ f : Bdy w s → ℤ, (∀ x, |f x| ≤ 2^(A*w)) →
      (∀ i, ∑ x, f x * t i x = 0) → ∑ x, f x * P.eval x = 0

private theorem depth_lemma (cross : CrossingRule) (N J : ℕ)
    (hJ : 0 < J) (hN : N*N ≤ J) (depth : ℕ) :
    ∀ (C A D : ℕ), 0 < D → ∀ᶠ w in atTop,
      ∀ s : ℕ, 0 < s → s ≤ N →
      ∀ P : Polygon N w s, P.Small C → P.energy < depth * (w/J) →
        P.Spans A (w/D) (2*(C+4*depth)) := by
  induction depth with
  | zero => simp
  | succ depth ih =>
    intro C A D hD
    let R := (2*N+C+A+C) * (2*J)
    have hD' := Nat.mul_pos hD (show 0 < 2 by decide)
    have hcross := cross R (D*2) hD'
    have hchild := ih (C+4) A (D*2) hD'
    filter_upwards [(tendsto_div_const J hJ).eventually hcross,
      hchild, eventually_ge_atTop J, eventually_exp (2*C+100) 2 D hD] with w hw child ge grows
    intro s hs hsN P hP hen
    let k := w/J
    have hk : k ≤ w := Nat.div_le_self ..
    have hwpos : 0 < w := hJ.trans_le ge
    by_cases plan : Noncrossing (P.web.Fat k)
    · have hkN : (N*N)*k ≤ w := (Nat.mul_le_mul_right k hN).trans (Nat.mul_div_le ..)
      rw [add_mul] at grows
      have gd : w/D ≤ w := Nat.div_le_self ..
      have gd35 : w/D ≤ 35*w := gd.trans (Nat.le_mul_of_pos_left w (by decide))
      have save := grows.trans (Nat.pow_le_pow_right (by decide) gd35)
      refine ⟨Unit, inferInstance, fun _ => P.eval, by simpa using (one_le_pow₀ (show 1 ≤
        (2:ℕ) by decide) (n := w/D)), fun _ => hP.thin hkN hs hsN save plan,
        fun _ x => (hP.eval_bound x).trans ?_, fun _ _ hz => hz ()⟩
      exact pow_le_pow_right₀ (by decide) (Nat.mul_le_mul_right w
        (Nat.mul_le_mul_left 2 (Nat.le_add_right C _)))
    obtain ⟨S⟩ := spot plan
    obtain ⟨r,t,hr,test⟩ := hw
    -- Resolve each term, then apply the induction hypothesis to its
    -- smaller polygon. Keep each family of test functions together.
    choose Q hQ using fun i => S.child (t i) hk hP
    rw [Nat.succ_mul] at hen
    choose I fin v hv using fun i => child s hs hsN (Q i) (hQ i).1
      (Nat.add_lt_add_iff_right.mp ((hQ i).2.1.trans_lt hen))
    refine ⟨Sigma I, inferInstance, fun p => v p.1 p.2, ?_, fun p => (hv p.1).2.1 p.2, ?_, ?_⟩
    · rw [Fintype.card_sigma]
      refine (Finset.sum_le_sum (fun i _ => (hv i).1)).trans ?_
      rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, Fintype.card_fin]
      refine (Nat.mul_le_mul_right _ hr).trans ?_
      rw [← pow_add]
      have kd : k/(D*2) ≤ w/(D*2) := Nat.div_le_div_right hk
      apply Nat.pow_le_pow_right (by decide)
      change k/(D*2)+_ ≤ _
      rw [← Nat.div_div_eq_div_mul w] at kd ⊢
      refine (Nat.add_le_add_right kd _).trans ?_
      rw [← two_mul]
      exact Nat.mul_div_le ..
    · intro p x
      rw [Nat.mul_succ, add_comm (4*depth), ← add_assoc]
      exact (hv p.1).2.2.1 p.2 x
    intro f hf zero
    have pull (u : P.All.el → ℤ) :
        ∑ z : Bdy w s × P.Ω.el, f z.1 * S.kernel z * u z =
          ∑ x, f x * (∑ y : P.Ω.el, S.kernel (x,y) * u (x,y)) := by
      simp only [Fintype.sum_prod_type, Finset.mul_sum, mul_assoc]
      rfl
    simp_rw [S.eval_test]
    rw [← pull]
    apply test (Bdy w s × P.Ω.el) S.a S.b S.c S.d (fun z => f z.1 * S.kernel z)
    · refine (Finset.sum_le_sum (g := fun _ => (2:ℤ)^(A*w)*2^(C*w)) (fun z _ => ?_)).trans ?_
      · rw [abs_mul]
        refine mul_le_mul (hf _) ?_ (abs_nonneg _) (by positivity)
        unfold Spot.kernel
        split
        · exact hP.weight _
        · simp
      rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_prod,card_bdy]
      have big := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2)
        (Nat.mul_le_mul_left (2*w) hsN)) hP.card
      refine (mul_le_mul_of_nonneg_right (by exact_mod_cast big :
        ((2^(2*w*s)*Fintype.card P.Ω.el:ℕ):ℤ) ≤ 2^(2*w*N)*2^(C*w)) (by positivity)).trans ?_
      simp only [← pow_add]
      apply pow_le_pow_right₀ (by decide)
      change _ ≤ R*k
      rw [show R*k = (2*N+C+A+C)*(2*J*k) from mul_assoc ..]
      refine le_trans (le_of_eq ?_) (Nat.mul_le_mul_left _ (div_lower w J hJ ge))
      rw [mul_right_comm 2 w N, ← add_mul, ← add_mul, ← add_mul, ← add_assoc (2*N+C)]
    · intro i
      have h := (hv i).2.2.2 f hf (fun j => zero ⟨i,j⟩)
      simp_rw [(hQ i).2.2] at h
      exact (pull (S.resolved (t i))).trans h

theorem straighten (cross : CrossingRule) (N C : ℕ) :
    ∃ B, ∀ A, ∀ᶠ w in atTop,
      ∀ s : ℕ, 0 < s → s ≤ N →
      ∀ P : Polygon N w s, P.Small C → P.Spans A (w/2) B := by
  let J := N*N+1
  have hJ : 0 < J := Nat.succ_pos _
  let cap := (N*N) * (32 * (N*N))
  refine ⟨2*(C+4*(cap*(2*J)+1)), fun A => ?_⟩
  filter_upwards [depth_lemma cross N J hJ (Nat.le_succ _) (cap*(2*J)+1)
    C A 2 (by decide), eventually_ge_atTop J] with w h hw
  intro s hs hsN P hP
  have he : P.energy < (cap*(2*J)+1) * (w/J) := calc
    _ ≤ (N*N) * (32*w*(N*N)) := energy_le P.web hP.load
    _ = cap*w := by unfold cap; rw [mul_right_comm 32, ← mul_assoc]
    _ ≤ cap*(2*J) * (w/J) := by
      simpa only [mul_assoc cap] using Nat.mul_le_mul_left _ (div_lower w J hJ hw)
    _ < _ := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.div_pos hw hJ)
  exact h s hs hsN P hP he

end Polygon

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch
