-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.PatchPolygon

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

noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch
open Crossing
/-- Four sites in increasing order. -/
structure Quad N where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  ab : a < b
  bc : b < c
  cd : c < d
  bound : d < N

variable {N «w» s «k» : ℕ}
namespace Quad
variable (q : Quad N)
def e13 : Edge N := ⟨q.a, q.c, q.ab.trans q.bc |>.le, q.cd.trans q.bound⟩
def e24 : Edge N := .«mk» q.b q.d V q.bc.trans q.cd le q.bound
def e12 : Edge N := .«mk» q.a q.b q.ab.le <| q.bc.trans <| q.cd.trans q.bound
def e34 : Edge N := .«mk» q.c q.d q.cd.le q.bound
def e23 : Edge N := .«mk» q.b q.c q.bc.le <| q.cd.trans q.bound
def e14 : Edge N := .«mk» q.a q.d V q.ab.trans F q.bc.trans q.cd le q.bound
section
variable (f : Edge N → ℕ)
def cross := f q.e13 + f q.e24
def horiz := f q.e12 + f q.e34
def vert := f q.e23 + f q.e14
end

/-- Strict uncrossing inequalities. -/
lemma drop {«u» v}: «u»+v ≤ «k» → «u»*q.horiz potential + v*q.vert potential + «k»
    ≤ «k»*q.cross potential :=
  by
  have auxLemma (e : Edge N) :
    potential e = C e.tgt e.src * C N C e.tgt T e.src ℤ
  rw [potential, Nat.cast_mul, Nat.cast_sub <| Nat.sub_le .. |>.trans e.lt.le, Nat.cast_sub e.le]
  intro h
  have hab := q.ab
  have hbc := q.bc
  have hcd := q.cd
  have hn := q.bound
  have vert : q.vert potential < q.cross potential
  rw [← Int.ofNat_lt]
  simp only [Quad.vert, cross, Nat.cast_add, auxLemma, e23, e14, e13, e24]
  linarith  [mul_pos (show OVal T q.b ℤ - q.a by omega) <| show OVal T q.d ℤ - q.c by omega]
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le h
  linarith only [Nat.mul_le_mul_left «u» (by
    rw [← Int.ofNat_lt]
    simp only [Quad.horiz, cross, Nat.cast_add, auxLemma, e12, e34, e13, e24]
    linarith only [mul_pos (show OVal T q.c ℤ - q.b by omega)
      <| show OVal N - C q.d T q.a ℤ by omega] : q.horiz potential < q.cross potential),
        Nat.mul_le_mul_left v vert,
    Nat.mul_le_mul_left r <| show 1 ≤ q.cross potential by omega]
end Quad

namespace Polygon
variable {«P» : Polygon N «w» s}
structure Spot («P» : Polygon N «w» s) «k» where
  q : Quad N
  a : P.All.el → Label «k»
  b : P.All.el → Label «k»
  c : P.All.el → Label «k»
  d : P.All.el → Label «k»
  la : «Local» q.a a
  lb : «Local» q.b b
  lc : «Local» q.c c
  ld : «Local» q.d d
  core : Web N P.All
  ok z : P.web.Ok z ↔ core.Ok z ∧ a z = c z ∧ b z = d z
  cost f : P.web.cost f = core.cost f + «k» * q.cross f

namespace Spot
variable (spt : P.Spot «k»)
section
variable (z : P.All.el)
open Classical in
def kernel := if spt.core.Ok z then P.g z else 0
def test : ℤ :=
  if spt.a z = spt.c z ∧ spt.b z = spt.d z then 1 else 0
end
theorem eval_test x : P.eval x = S y spt.kernel (x,y) * spt.test (x,y) := by
  classical
  apply Finset.sum_congr rfl
  intro y _
  simp  [kernel, test, mul_ite, mul_one, mul_zero, ← ite_and]
  exact if_congr (spt.ok _ |>.trans and_comm) rfl rfl

def resolved (t : Term «k») (z : P.All.el)  := t.contract F spt.a z F spt.b z F spt.c z <| spt.d z

/-! Auxiliary endpoint states, in square order. -/

variable (t : Term «k»)
abbrev Color := Label t.u × Label t.v
abbrev Tuple := Color t × Color t × Color t × Color t
def aux  :=
  Space.atom F Color t spt.q.a |>.prod
    <| Space.atom F Color t spt.q.b |>.prod
      <| Space.atom F Color t spt.q.c |>.prod <| Space.atom F Color t spt.q.d

/-- Constraints on new strands. -/
abbrev linked (r : Tuple t)  :=
  r.1.1 = r.2.1.1 ∧ r.2.2.1.1 = r.2.2.2.1 ∧
  r.2.1.2 = r.2.2.1.2 ∧ r.1.2 = r.2.2.2.2

def weight (z : P.All.el) (r : Tuple t)  :=
  t.t₁ F spt.a z r.1.1 r.1.2 *
  t.t₂ F spt.b z r.2.1.1 r.2.1.2 *
  t.t₃ F spt.c z r.2.2.1.1 r.2.2.1.2 *
  t.t₄ F spt.d z r.2.2.2.1 r.2.2.2.2

/-! ## The new polygon  -/

abbrev AuxΩ := P.Ω.prod <| spt.aux t
abbrev New := Joint «w» s <| spt.AuxΩ t
section
variable (z : V spt.New t el)
def fst : P.All.el := (z.1,z.2.1)
def snd : Tuple t := z.2.2
lemma lift {i } {α } {f : P.All.el → α} (h : «Local» i f) :
    «Local» i (f <| spt.fst t ·) := names «S» x y h «S» Res spt.fst <| spt.fst ..
theorem aux_local :
    «Local» spt.q.a (spt.snd t · |>.1) ∧
    «Local» spt.q.b (ν z (spt.snd t z).2.1) ∧
    «Local» spt.q.c (ν z (spt.snd t z).2.2.1) ∧
    «Local» spt.q.d ν z (spt.snd t z).2.2.2 :=
  ⟨names _ _ _ rfl, names _ _ _ rfl, names _ _ _ rfl, names _ _ _ rfl⟩

def newKernel :=
  P.g G spt.fst t z * spt.weight t G spt.fst t z G spt.snd t z
end

/-- Polygon after installing one term of the crossing resolution. -/
theorem child {«C» } : «k» ≤ «w» → P.Small «C» → ∃ «Q» : Polygon N ..,
      Q.Small B «C» 4 ∧ Q.energy + «k» ≤ P.energy ∧
      Q x Q.eval x =
        S y spt.kernel (x,y) * spt.resolved t (x,y) := by
  have auxLemma z :
    spt.resolved t z = S r if linked t r then spt.weight t z r else 0
  simp only [resolved, Term.contract, Tuple, Color, Fintype.sum_prod_type,
    linked, ite_and, Finset.sum_ite_irrel, Finset.sum_const_zero, Fintype.sum_ite_eq, weight]
  apply Finset.sum_congr rfl
  intro i _
  conv_lhs => enter [2, j]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl μ _ _ Finset.sum_comm
  intro hk hP
  classical
  obtain ⟨«W»,ok,cost⟩ : ∃ «W» : Web ..,
    (Q z W.Ok z ↔ spt.core.Ok G spt.fst t z ∧ linked t G spt.snd t z) ∧
    Q f W.cost f =
      spt.core.cost f + (t.u * spt.q.horiz f + t.v * spt.q.vert f)
  obtain ⟨ha,hb,hc,hd⟩ := spt.aux_local t
  obtain ⟨W₁,ok₁,c₁⟩ := (⟨ν e let d := spt.core.strand e
    .«mk» d.d _ _ G spt.lift t d.la <| spt.lift t d.lb⟩ : Web ..).add (e := spt.q.e12) ⟨t.u, _, _,
      ha.post Prod.fst, hb.post Prod.fst⟩
  obtain ⟨W₂,ok₂,c₂⟩ := W₁.add (e := spt.q.e34) ⟨t.u, _, _, hc.post Prod.fst, hd.post Prod.fst⟩
  obtain ⟨W₃,ok₃,c₃⟩ := W₂.add (e := spt.q.e23) ⟨t.v, _, _, hb.post Prod.snd, hc.post Prod.snd⟩
  obtain ⟨W₄,ok₄,c₄⟩ := W₃.add (e := spt.q.e14) ⟨t.v, _, _, ha.post Prod.snd, hd.post Prod.snd⟩
  refine ⟨W₄, ν z J, ν f J⟩
  simp  [ok₄,ok₃,ok₂,ok₁,and_assoc]
  rfl
  simp  [c₄,c₃,c₂,c₁,Quad.horiz,Quad.vert,mul_add,add_assoc]
  rfl
  refine ⟨.«mk» _ «W» _ <| by
    obtain ⟨ha,hb,hc,hd⟩ := spt.aux_local t
    have hg : Separable ν z P.g <| spt.fst t z :=
      names «S» x y P.sep «S» Res spt.fst <| spt.fst ..
    exact hg.mul <| (spt.lift t spt.la |>.pair ha |>.post ν r t.t₁ r.1 r.2.1
        r.2.2).separable.mul
      (X spt.lift t spt.lb pair hb |>.post ν r t.t₂ r.1 r.2.1 r.2.2).separable |>.mul
          (V X spt.lift t spt.lc pair hc post ν r t.t₃ r.1 r.2.1 r.2.2).separable |>.mul
            (V X spt.lift t spt.ld pair hd post ν r t.t₄ r.1 r.2.1 r.2.2).separable,receipt J J
                J,J,ν x J⟩
  change Fintype.card (P.Ω.el × Tuple t) ≤ _
  rw [Fintype.card_prod]
  apply X Nat.mul_le_mul_right _ hP.card trans
  simp only [Tuple, Color, Label, Fintype.card_prod, Fintype.card_fin, ← pow_add]
  apply Nat.pow_le_pow_right
  decide
  rw [add_mul]; have := t.width; omega
  intro z
  change |spt.newKernel ..| ≤ _
  rw [newKernel, abs_mul]
  refine (mul_le_of_le_one_right F abs_nonneg _ <| by
    have mul {a b : ℤ} (h : |a| ≤ 1) (g : |b| ≤ 1) : |a*b| ≤ 1
    grind
    exact mul G mul G mul Res t.bound₁ Res t.bound₂ Res t.bound₃ <| t.bound₄ ..).trans
    <| V hP.weight _ trans <| pow_le_pow_right₀ (by decide) <| Nat.mul_le_mul_right _ <| by omega
  intro i
  apply le_trans _ <| hP.load i
  rw [cost, spt.cost, (by
    grind [Quad.horiz, Quad.cross, inc, Quad.e12, Quad.e34, Quad.e13, Quad.e24] : spt.q.horiz _ =
      spt.q.cross F inc i), (by
    grind [Quad.vert, Quad.cross, inc, Quad.e23, Quad.e14, Quad.e13, Quad.e24] : spt.q.vert _ =
      spt.q.cross F inc i), ← add_mul]
  exact add_le_add le_rfl <| Nat.mul_le_mul_right _ t.width
  change W.cost _ + «k» ≤ P.web.cost _
  simpa only [cost, spt.cost, add_assoc] using add_le_add le_rfl <| spt.q.drop t.width
  change (∑ p : P.Ω.el × Tuple t,
    if W.Ok _ then P.g _ * spt.weight .. else 0) = _
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro y _
  erw [auxLemma, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  simp only [kernel, ite_mul, zero_mul]
  simp  [mul_ite, mul_zero, ← ite_and]
  exact if_congr F ok _ rfl rfl
end Spot
end Polygon

/-! ## Propagating integer tests through a patch

Uncross one pair of wires at a time. The height of each polygon in
the resulting family is independent of the size of the tests. -/

open Filter
def tendsto_div_const D (hD: OVal D):= tendsto_atTop.2 ν n eventually_ge_atTop _ |>.mono k
    Nat.le_div_iff_mul_le hD |>.mpr

theorem eventually_exp a b D : OVal D → tail «w» atTop a*«w»+b ≤ eK  cap «w» D := by
  intro hD
  let d := D*2
  have hd : OVal d
  apply Nat.mul_pos hD
  decide
  filter_upwards [tendsto_div_const d hd |>.eventually
    <| eventually_ge_atTop _] with «w» h
  let n := «w»/d
  let localVal := u n
  calc
    a*«w»+b ≤ a*M d localVal+b*localVal :=
      add_le_add (Nat.mul_le_mul_left _ <| by
    rw [mul_comm,add_mul,one_mul]
    exact Nat.lt_div_mul_add hd |>.le) <| Nat.le_mul_of_pos_right _ <| by omega
    _ ≤ eK n * eK n := by
      rw [← mul_assoc, ← add_mul]
      exact Nat.mul_le_mul F h.trans Nat.lt_two_pow_self.le Nat.lt_two_pow_self
    _ ≤ _ := by
      rw [← pow_add]
      apply Nat.pow_le_pow_right
      decide
      have : n = «w»/D/2 := Nat.div_div_eq_div_mul .. |>.symm
      omega

theorem div_lower «w» D : OVal D → D ≤ «w» → «w» ≤ 2*D*cap «w» D := by
  intro hD hw
  rw [mul_assoc,mul_comm D]
  have h : D ≤ «w»/D*D := Nat.le_mul_of_pos_left _ <| Nat.div_pos hw hD
  have := Nat.lt_div_mul_add (a := «w») hD
  omega

namespace Polygon
variable {N «w» s «k» «C» «B» : ℕ}
def Spans («P» : Polygon N «w» s) (A d «B» : ℕ)  :=
  ∃ (I : Type) (_ : Fintype I) (t : I → Bdy .. → ℤ),
    Fintype.card I ≤ eK d ∧
    (Q i Thin F t i M 100 «w» <| List.ofFn id) ∧
    (R i x |t i x| ≤ eK  M «B» «w») ∧
    ∀ f : Bdy .. → ℤ, (Q x |f x| ≤ eK  M A «w») →
      (Q i S x f x * t i x = 0) → S x f x * P.eval x = 0

variable (cross : CrossingRule)
include cross
theorem depth_lemma N «J»
    (hJ : OVal «J») (hN : N*N ≤ «J») depth :
    ∀ «C» A D, OVal D → tail «w» atTop Q s OVal s → s ≤ N →
      ∀ «P» : Polygon N «w» s, P.Small «C» → P.energy < depth * cap «w» «J» →
        P.Spans A cap «w» D M 2 B «C»  M 4 depth := by
  induction depth with
  | zero => simp
  | succ depth ih =>
    intro «C» A D hD
    let localVal := 2*N+«C»+A+«C»
    let «R» := localVal * M 2 «J»
    filter_upwards [tendsto_div_const «J» hJ |>.eventually <| cross «R» M D 2 <| by omega,
      ih _ A M D 2 <| by omega,eventually_ge_atTop «J»,eventually_exp _ 2 D hD] with «w» hw child ge
        grows
    intro s hs hsN «P» hP hen
    let «k» := «w»/«J»
    have hk : «k» ≤ «w» := Nat.div_le_self ..
    by_cases plan : Noncrossing <| P.web.Fat «k»
    rw [add_mul] at grows
    have gd : «w»/D ≤ «w» := Nat.div_le_self ..
    refine ⟨Unit, inferInstance, _, by simpa using one_le_pow₀ <| by decide, k hP.thin
      F X Nat.mul_le_mul_right «k» hN trans Res Nat.mul_div_le hs hsN (grows.trans <|
        Nat.pow_le_pow_right (by decide) <| by omega) plan,
      μ _ x hP.eval_bound x |>.trans J, names _ _ hz hz ()⟩
    apply pow_le_pow_right₀ _ <| Nat.mul_le_mul_right «w» <| by omega
    decide
    obtain ⟨«S»⟩ : Nonempty <| P.Spot «k»
    unfold Noncrossing at plan
    push Not at plan
    obtain ⟨_,_,_,_,ab,bc,cd,⟨e,rfl,rfl,he⟩,⟨p,rfl,rfl,hp⟩,_⟩ := plan
    obtain ⟨a,c,«W»,la,lc,dW,okW,costW⟩ := P.web.split he
    obtain ⟨b,d,«V»,lb,ld,_,okV,costV⟩ := W.split (by rwa [dW p ν e ab.ne
        <| congrArg _ e.symm] : «k»
      ≤ W.d p)
    refine .intro ⟨.«mk» _ _ _ _ ab bc cd p.lt, a,b,c,d,la,lb,lc,ld,«V»,ν z J,ν f J⟩
    rw [okW,okV,and_assoc,@and_comm <| b z = d z]
    change _ = _ + «k» * (f e + f p)
    grind
    obtain ⟨r,t,hr,test⟩ := hw
    choose «Q» hQ drop eq using ν i S.child F t i hk hP
    rw [Nat.succ_mul] at hen
    choose I fin v hc ht hb htest using ν i child s hs hsN _ F hQ i
      <| Nat.add_lt_add_iff_right.mp <| drop i |>.trans_lt hen
    refine ⟨Sigma I, inferInstance, _, J, ν p ht p.1 p.2, J, J⟩
    rw [Fintype.card_sigma]
    apply (Finset.sum_le_sum μ i _ hc i).trans
    simp
    apply Nat.mul_le_mul_right _ hr |>.trans
    rw [← pow_add]
    let localVal'' := «k»/M D 2
    have kd : localVal'' ≤ «w»/M D 2 := Nat.div_le_div_right hk
    apply Nat.pow_le_pow_right <| by decide
    change localVal''+_ ≤ _
    rw [← Nat.div_div_eq_div_mul «w»] at kd ⊢
    omega
    grind
    intro f hf zero
    have pull («u» : P.All.el → ℤ) :
        ∑ z : Bdy .. × P.Ω.el, f z.1 * S.kernel z * «u» z =
          S x f x * S y S.kernel (x,y) * «u» (x,y)
    simp only [Fintype.sum_prod_type, Finset.mul_sum, mul_assoc]
    rfl
    simp_rw [S.eval_test]
    rw [← pull]
    apply test ..
    let localVal' := «C»*«w»
    refine (Finset.sum_le_sum (g := k eK  M A «w» * eK localVal') μ z _ J).trans J
    simp
    refine mul_le_mul F hf _ J F abs_nonneg _ <| by positivity
    unfold Spot.kernel
    split
    exact hP.weight _
    simp
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_prod,card_bdy]
    apply (mul_le_mul_of_nonneg_right (by exact_mod_cast G Nat.mul_le_mul G Nat.pow_le_pow_right (by
      decide) G Nat.mul_le_mul_left _ hsN hP.card :
      T M eK M M 2 «w» s F Fintype.card P.Ω.el ℤ ≤ eK M M 2 «w» N * eK localVal')
          <| by positivity).trans
    simp  [← pow_add]
    apply pow_le_pow_right₀ <| by decide
    rw [show «R»*«k» = localVal*M M 2 «J»  «k» from mul_assoc ..]
    exact le_trans (le_of_eq <| by ring) <| Nat.mul_le_mul_left _ <| div_lower «w» «J» hJ ge
    intro i
    have h := htest i f hf (zero ⟨i,·⟩)
    simp_rw [eq] at h
    exact pull _ |>.trans h

theorem straighten N «C» :
    E «B» Q A tail «w» atTop Q s OVal s → s ≤ N →
      ∀ «P» : Polygon N «w» s, P.Small «C» → P.Spans A cap «w» 2 «B» := by
  let localVal := N*N
  let «J» := u localVal
  have hJ : OVal «J» := Nat.succ_pos _
  let «cap» := localVal * 32 * N*N
  let localVal' := 2*«J»
  use 2*B «C»  M 4 u M «cap» localVal'
  intro A
  filter_upwards [depth_lemma cross N «J» hJ F Nat.le_succ _ _
    «C» A 2 <| by decide, eventually_ge_atTop «J»] with «w» h hw
  intro s hs hsN «P» hP
  exact h s hs hsN «P» hP <| calc
    _ ≤ localVal * M M 32 «w»  localVal := energy_le P.web hP.load
    _ = «cap»*«w» := by ring
    _ ≤ «cap»*localVal' * cap «w» «J» := by
      simpa only [mul_assoc «cap»] using Nat.mul_le_mul_left _ <| div_lower «w» «J» hJ hw
    _ < _ := Nat.mul_lt_mul_of_pos_right F Nat.lt_succ_self _ <| Nat.div_pos hw hJ
