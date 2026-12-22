module -- Revised for ShortFLT9, adapted from OpenAI.

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import OAI.NumberTheory.Transcendence.Tensor.Diagonal.DiskBasic

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.LinearCombination

/-!
# Euler certificate of the disk identity

The cut faces are the orbits of the corner permutation, with breaks at
the boundary stubs. We show that for connected maps with nonempty boundary
the disk identity is characterized by:

* a dimension count on the space of cut-face potentials (Euler formula),
* an order condition on the cut faces running along the boundary.

This is a discrete Stokes argument using duality: disk is equivalent to
the possibility of integrating every flow into cut-face potentials
with prescribed boundary traces.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler

open Function Module
open scoped Classical

section Prefix

variable {n : ℕ}

theorem cycle_induction [NeZero n] {P : Fin n → Prop} (base : P 0)
    (step : ∀ i, P i → P (i+1)) (i : Fin n) : P i := by
  obtain _|n := n
  · exact Fin.elim0 i
  exact Fin.induction base (fun j => by simpa [Fin.coeSucc_eq_succ] using step j.castSucc) i

/-- A single linear choice of potential works for all balanced inputs. -/
theorem linear_potential [NeZero n] {X : Type} [AddCommMonoid X] [Module ℚ X]
    (z : Fin n → X →ₗ[ℚ] ℚ) :
    ∃ c : Fin n → X →ₗ[ℚ] ℚ, ∀ x, ∑ i, z i x = 0 → ∀ i, c (i+1) x - c i x = z i x := by
  obtain _|n := n
  · exact (NeZero.ne 0 rfl).elim
  let c : Fin (n+1) → X →ₗ[ℚ] ℚ := Fin.induction 0 fun i r => r + z i.castSucc
  refine ⟨c,fun x h => ?_⟩
  have aux (i : Fin n) : c (i.castSucc+1) x - c i.castSucc x = z i.castSucc x := by
    simp [c, Fin.coeSucc_eq_succ]
  refine Fin.lastCases ?_ aux
  have : ∑ i, (c (i+1) x - c i x) = ∑ i, z i x := by
    rw [Finset.sum_sub_distrib, h]
    exact sub_eq_zero.mpr (Equiv.sum_comp (Equiv.addRight 1) fun i => c i x)
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc (fun i => z i x)] at this
  simp only [aux] at this
  exact add_left_cancel this

theorem potential_exists [NeZero n] (x : Fin n → ℚ) (h : ∑ i, x i = 0) :
    ∃ c : Fin n → ℚ, ∀ i, c (i+1) - c i = x i := by
  obtain ⟨c,hc⟩ := linear_potential (LinearMap.proj : Fin n → (Fin n → ℚ) →ₗ[ℚ] ℚ)
  exact ⟨fun i => c i x, hc x h⟩

private theorem area_aux (x y c : Fin (n+1) → ℚ)
    (hc : ∀ i : Fin n, c i.succ - c i.castSucc = x i.castSucc) :
    area (List.ofFn fun i => (x i, y i)) +
      (2*c 0 + ∑ i, x i) * ∑ i, y i =
      ∑ i, (2*c i + x i) * y i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ht := ih (x ∘ Fin.succ) (y ∘ Fin.succ) (c ∘ Fin.succ) (fun i => hc i.succ)
    have hs : c (Fin.succ 0) - c 0 = x 0 := hc 0
    simp only [comp_apply] at ht
    rw [List.ofFn_succ, area_cons, List.sum_ofFn,
      Fin.sum_univ_succ x, Fin.sum_univ_succ y,
      Fin.sum_univ_succ (fun i => (2*c i + x i)*y i)]
    -- Subtract the tail formula. The two cross terms supply the
    -- contribution from the initial edge.
    rw [← ht, sub_eq_iff_eq_add.mp hs]
    simp only [wedge, Prod.fst_sum, Prod.snd_sum]
    grobner

theorem area_formula [NeZero n] (x y c : Fin n → ℚ)
    (hc : ∀ i, c (i+1) - c i = x i) (hy : ∑ i, y i = 0) :
    area (List.ofFn fun i => (x i, y i)) = ∑ i, (2*c i + x i) * y i := by
  obtain _|n := n
  · exact (NeZero.ne 0 rfl).elim
  simpa [hy] using (area_aux x y c (fun i => by simpa [Fin.coeSucc_eq_succ] using hc i.castSucc))

end Prefix

variable {V : Type}

def rot : Equiv.Perm (Dart V) := (Equiv.refl V).prodCongr (Equiv.addRight 1)

theorem rot_apply (d : Dart V) : rot d = (d.1,d.2+1) := rfl

def face (G : Map V) : Equiv.Perm (Dart V) := G.involutive.toPerm.trans rot

theorem face_apply (G : Map V) (d : Dart V) : face G d = rot (G.flip d) := rfl

structure Net (V : Type) (b : ℕ) where
  g : Map V
  t : Fin b → Dart V
  inj : Injective t
  fixed : ∀ i, g.flip (t i) = t i
  conn : g.Preconn

namespace Net

variable {b : ℕ} (n : Net V b)

def boundary : List (Dart V) := List.ofFn n.t

theorem mem (i : Fin b) : n.t i ∈ n.boundary := by simp [boundary]

theorem nodup : n.boundary.Nodup := List.nodup_ofFn.mpr n.inj

theorem fixed_of_mem (d : Dart V) (hd : d ∈ n.boundary) : n.g.flip d = d := by
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hd
  exact n.fixed i

theorem other {d : Dart V} (hd : d ∉ n.boundary) : n.g.flip d ∉ n.boundary :=
  fun he => hd (by rwa [← n.g.flip_flip d, n.fixed_of_mem _ he])

def A : Submodule ℚ (Dart V → ℚ) where
  carrier := {x | ∀ d ∉ n.boundary, x (n.g.flip d) = -x d}
  add_mem' hx hy := fun d hd => by
    simp only [Pi.add_apply, hx d hd, hy d hd, neg_add]
  zero_mem' := fun _ _ => by simp
  smul_mem' r _ hx := fun d hd => by simp [hx d hd]

def B : n.A →ₗ[ℚ] (V → ℚ) where
  toFun x v := ∑ p, x.val (v,p)
  map_add' _ _ := by ext; simp [Finset.sum_add_distrib]
  map_smul' _ _ := by ext; simp [Finset.mul_sum]

theorem flow_iff (x : n.A) : n.g.Flow n.boundary x.val ↔ n.B x = 0 :=
  ⟨fun h => funext h.sum, fun h => ⟨fun v => congrFun h v, x.property⟩⟩

def C : Submodule ℚ (Dart V → ℚ) where
  carrier := {c | ∀ d ∉ n.boundary, c (face n.g d) = c d}
  add_mem' hx hy := fun d hd => by simp [hx d hd, hy d hd]
  zero_mem' := fun _ _ => rfl
  smul_mem' r _ hx := fun d hd => by simp [hx d hd]

theorem cross (c : n.C) {d : Dart V} (hd : d ∉ n.boundary) :
    c.val (rot d) = c.val (n.g.flip d) := by simpa [face_apply] using c.property _ (n.other hd)

def deriv (c : Dart V → ℚ) (d : Dart V) : ℚ := c (rot d) - c d

theorem flow_deriv (c : n.C) : n.g.Flow n.boundary (deriv c.val) := by
  constructor
  · intro v
    unfold deriv
    rw [Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr (Equiv.sum_comp (Equiv.addRight 1) fun p => c.val (v,p))
  · intro d hd
    have h : c.val (rot (n.g.flip d)) = c.val d := c.property d hd
    simp [deriv, h, n.cross c hd]

def toFlow {x : Dart V → ℚ} (hx : n.g.Flow n.boundary x) : LinearMap.ker n.B :=
  ⟨⟨x,hx.neg⟩, (n.flow_iff _).mp hx⟩

def D [NeZero b] : n.C →ₗ[ℚ] LinearMap.ker n.B × ℚ where
  toFun c := (n.toFlow (n.flow_deriv c), c.val (n.t 0))
  map_add' x y := Prod.ext (Subtype.ext <| Subtype.ext <| funext fun d =>
    show deriv (x.val + y.val) d = deriv x.val d + deriv y.val d by
      simp [deriv, add_sub_add_comm]) rfl
  map_smul' r x := Prod.ext (Subtype.ext <| Subtype.ext <| funext fun d =>
    show deriv (r • x.val) d = r • deriv x.val d by simp [deriv, mul_sub]) rfl

theorem D_injective [NeZero b] : Injective n.D := by
  rw [injective_iff_map_eq_zero]
  intro c hc
  have h₀ : c.val (n.t 0) = 0 := congrArg Prod.snd hc
  have h (d : Dart V) : c.val (rot d) = c.val d :=
    sub_eq_zero.mp (congrArg (fun p => p.1.val.val d) hc)
  have hp' (v : V) : ∀ p : Port, c.val (v,p) = c.val (v,0) := by
    exact cycle_induction rfl (fun p ih => (h (v,p)).trans ih)
  have hp (d : Dart V) : c.val d = c.val (d.1,0) := hp' _ _
  refine Subtype.ext (funext fun d => ?_)
  change c.val d = 0
  rw [← h₀, hp d, hp (n.t 0)]
  refine (n.conn _ _).const (fun v => c.val (v,0)) fun d => ?_
  by_cases hd : d ∈ n.boundary
  · rw [n.fixed_of_mem d hd]
  · rw [← hp d, ← hp (n.g.flip d), ← n.cross c hd, h]

private def single {α : Type} (a : α) (i : α) : ℚ :=
  if i = a then 1 else 0

private theorem sum_single_port (d : Dart V) (v : V) : ∑ p, single d (v,p) = single d.1 v := by
  obtain ⟨w,q⟩ := d
  by_cases h : v = w <;> simp [single, h]

private def endSpike (i : Fin b) : n.A := ⟨single (n.t i), by
  intro d hd
  have h : d ≠ n.t i := by rintro rfl; exact hd (n.mem i)
  have k : n.g.flip d ≠ n.t i := fun e => n.other hd (e.symm ▸ n.mem i)
  simp [single,h,k]⟩

private theorem B_endSpike (i : Fin b) :
    n.B (n.endSpike i) = single (n.t i).1 := funext (sum_single_port _)

private def spike (d : Dart V) : n.A := ⟨single d - single (n.g.flip d), by
  intro p _
  simp [single, n.g.involutive.injective.eq_iff,
    show n.g.flip p = d ↔ p = n.g.flip d from n.g.involutive.eq_iff]
  split_ifs <;> rfl⟩

private theorem B_spike (d : Dart V) : n.B (n.spike d) = single d.1 - single (n.g.flip d).1 := by
  ext v
  simp [B, spike, Finset.sum_sub_distrib, sum_single_port]
private theorem range_single [NeZero b] (v : V) : ∃ z, n.B z = single v := by
  refine (n.conn (n.t 0).1 v).induct (P := fun w => ∃ z, n.B z = single w) ⟨_, n.B_endSpike _⟩ ?_
  rintro w p ⟨z,hz⟩
  exact ⟨z - n.spike (w,p), by rw [map_sub, hz, B_spike]; simp⟩

theorem B_surjective [Fintype V] [NeZero b] : Surjective n.B := by
  choose z hz using n.range_single
  intro f
  refine ⟨∑ v, f v • z v, ?_⟩
  ext
  simp [map_sum, hz, single]

section Area

variable [Fintype V]

theorem totalFormula {G : Map V} {l : List (Dart V)}
    (x y c : Dart V → ℚ) (hc : deriv c = x) (hy : G.Flow l y) :
    totalArea (pair x y) = ∑ d, (2*c d + x d)*y d := by
  rw [totalArea_eq, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun v _ => ?_
  have := area_formula (fun p => x (v,p)) _ (fun p => c (v,p))
    (fun p => congrFun hc (v,p)) (hy.sum v)
  simpa [vertexArea, Port, List.ofFn_succ] using this

theorem boundarySum {y : Dart V → ℚ} (hy : n.g.Flow n.boundary y) : ∑ i, y (n.t i) = 0 := by
  simpa [boundary, List.map_ofFn, List.sum_ofFn] using hy.boundary_sum n.nodup n.fixed_of_mem

theorem outerFormula [NeZero b] (x y : Dart V → ℚ) (z : Fin b → ℚ)
    (hz : ∀ i, z (i+1) - z i = x (n.t i)) (hy : n.g.Flow n.boundary y) :
    area (n.boundary.map fun d => (x d,y d)) = ∑ i, (2*z i + x (n.t i))*y (n.t i) := by
  rw [boundary, List.map_ofFn]
  exact area_formula _ _ _ hz (n.boundarySum hy)

private def discrepancy (a : Dart V → ℚ) (w : Fin b → ℚ) : n.A →ₗ[ℚ] ℚ where
  toFun y := ∑ d, a d * y.val d - ∑ i, w i * y.val (n.t i)
  map_add' _ _ := by
    simp [mul_add, Finset.sum_add_distrib]
    exact (sub_add_sub_comm ..).symm
  map_smul' r _ := by simp [mul_left_comm _ r, mul_sub, Finset.mul_sum]

variable [NeZero b]

private theorem exact_discrepancy (a : Dart V → ℚ) (w : Fin b → ℚ)
    (h : ∀ y, n.B y = 0 → n.discrepancy a w y = 0) :
    ∃ s : V → ℚ, (∀ i, a (n.t i) - w i = s (n.t i).1) ∧
      (∀ d, a d - a (n.g.flip d) = s d.1 - s (n.g.flip d).1) := by
  have k (y z : n.A) (e : n.B y = n.B z) : n.discrepancy a w y = n.discrepancy a w z := by
    rw [← sub_eq_zero, ← map_sub]; exact h _ (by simp [e])
  choose u hu using n.range_single
  refine ⟨fun v => n.discrepancy a w (u v), ?_, ?_⟩
  · intro i
    have e := k (n.endSpike i) (u (n.t i).1) (by rw [B_endSpike, hu])
    simpa [discrepancy, endSpike, single, n.inj.eq_iff] using e
  · intro d
    have e := k (n.spike d) (u d.1 - u (n.g.flip d).1) (by rw [B_spike, map_sub, hu, hu])
    have eq (j) : n.t j = n.g.flip d ↔ n.t j = d := by rw [← n.g.involutive.eq_iff, n.fixed]
    rw [map_sub] at e
    simpa [discrepancy, spike, single, eq, mul_sub, Finset.sum_sub_distrib] using e

def Follows (c : Dart V → ℚ) := ∀ i, c (face n.g (n.t i)) = c (n.t (i+1))

theorem integrate (h : n.g.Disk n.boundary) (x : Dart V → ℚ) (hx : n.g.Flow n.boundary x) (r : ℚ) :
    ∃ c : n.C, deriv c.val = x ∧ c.val (n.t 0) = r ∧ n.Follows c.val := by
  obtain ⟨c, hc⟩ : ∃ c, deriv c = x := by
    choose p hp using fun v => potential_exists _ (hx.sum v)
    exact ⟨fun d => p d.1 d.2, funext (fun d => hp _ _)⟩
  have hc' (d : Dart V) : c (rot d) - c d = x d := congrFun hc d
  obtain ⟨z,hz⟩ := potential_exists (fun i => x (n.t i)) (n.boundarySum hx)
  let a (d : Dart V) := 2*c d + x d
  let w (i : Fin b) := 2*z i + x (n.t i)
  have hd (y : n.A) (hy' : n.B y = 0) : n.discrepancy a w y = 0 := by
    have hy := (n.flow_iff y).mpr hy'
    exact sub_eq_zero.mpr <| (totalFormula _ _ _ hc hy).symm.trans <|
      (h _ (hx.pair hy)).trans (n.outerFormula _ _ _ hz hy)
  obtain ⟨s, hs, he⟩ := n.exact_discrepancy a w hd
  dsimp [a,w] at hs he
  let c' (d : Dart V) := c d - s d.1/2 + (r-z 0)
  have mem : c' ∈ n.C := by
    intro d hnot
    rw [face_apply]
    have hr (d : Dart V) : (rot d).1 = d.1 := rfl
    simp only [c', hr]
    linear_combination (norm := grind only) hc' (n.g.flip d) - he d / 2 + hx.neg d hnot / 2
  have trace (i : Fin b) : c' (n.t i) = z i + (r-z 0) := by
    have h := hs i
    rw [add_sub_add_right_eq_sub, ← mul_sub] at h
    dsimp [c']
    rw [← h, mul_div_cancel_left₀ _ (by decide : (2:ℚ) ≠ 0), sub_sub_cancel]
  have gradient (d : Dart V) : c' (rot d) - c' d = x d := by simpa [c', rot_apply] using hc' d
  refine ⟨⟨c',mem⟩, funext gradient, ?_, ?_⟩
  · exact (trace 0).trans (by rw [add_comm, sub_add_cancel])
  · intro i
    rw [face_apply, n.fixed]
    change c' (rot (n.t i)) = c' (n.t (i+1))
    rw [sub_eq_iff_eq_add.mp (gradient (n.t i)), trace, trace,
      ← add_assoc, ← hz, sub_add_cancel]

theorem integrated_area (c : n.C) (hf : n.Follows c.val)
    {y : Dart V → ℚ} (hy : n.g.Flow n.boundary y) :
    totalArea (pair (deriv c.val) y) = area (n.boundary.map (pair (deriv c.val) y)) := by
  let z (i : Fin b) := c.val (n.t i)
  have hz (i : Fin b) : z (i+1) - z i = deriv c.val (n.t i) := by
    simp [z, ← hf i, face_apply, n.fixed, deriv]
  rw [totalFormula _ _ _ rfl hy, n.outerFormula _ _ _ hz hy]
  let f d := (2*c.val d + deriv c.val d)*y d
  have hn (d : Dart V) (hd : d ∉ n.boundary) : f (n.g.flip d) = - f d := by
    have h : c.val (rot (n.g.flip d)) = c.val d := c.property d hd
    have factor (a b : ℚ) : 2*a + (b-a) = a+b := by
      rw [two_mul, add_assoc, add_sub_cancel]
    simp only [f, hy.neg d hd, deriv, h, n.cross c hd, factor]
    rw [mul_neg, add_comm]
  have hs := sum_boundary_eq n.nodup n.fixed_of_mem hn
  rw [← Fintype.sum_prod_type, boundary, List.map_ofFn, List.sum_ofFn] at hs
  exact hs.symm

theorem disk_iff : n.g.Disk n.boundary ↔ Surjective n.D ∧ ∀ c : n.C, n.Follows c.val := by
  constructor
  · intro h
    have g (p : LinearMap.ker n.B × ℚ) : ∃ c, n.D c = p ∧ n.Follows c.val := by
      obtain ⟨c,h₁,h₂,h₃⟩ := n.integrate h _ ((n.flow_iff p.1.val).mpr p.1.property) p.2
      exact ⟨c, Prod.ext (Subtype.ext <| Subtype.ext h₁) h₂, h₃⟩
    refine ⟨fun p => ?_, fun c => ?_⟩
    · obtain ⟨c,hc,_⟩ := g p; exact ⟨c,hc⟩
    · obtain ⟨c',hc',hf⟩ := g (n.D c)
      rwa [← n.D_injective hc']
  · rintro ⟨hs,hf⟩ u hu
    have hx : n.g.Flow n.boundary (fun d => (u d).1) :=
      ⟨fun v => by rw [← Prod.fst_sum,hu.sum]; rfl, fun d hd => congrArg Prod.fst (hu.neg d hd)⟩
    have hy : n.g.Flow n.boundary (fun d => (u d).2) :=
      ⟨fun v => by rw [← Prod.snd_sum,hu.sum]; rfl, fun d hd => congrArg Prod.snd (hu.neg d hd)⟩
    obtain ⟨c,hc⟩ := hs (n.toFlow hx,0)
    have e : deriv c.val = fun d => (u d).1 := congrArg (fun p => p.1.val.val) hc
    simpa only [e, pair, Prod.mk.eta] using n.integrated_area c (hf c) hy

end Area

private theorem surj_iff {U W : Type} [AddCommGroup U] [AddCommGroup W]
    [Module ℚ U] [Module ℚ W] [FiniteDimensional ℚ U] [FiniteDimensional ℚ W]
    (f : U →ₗ[ℚ] W × ℚ) (hi : Injective f) : Surjective f ↔ finrank ℚ U = finrank ℚ W + 1 := by
  rw [← finrank_self ℚ, ← finrank_prod]
  exact ⟨fun h => (LinearEquiv.ofBijective f ⟨hi,h⟩).finrank_eq,
   fun h => (LinearMap.injective_iff_surjective_of_finrank_eq_finrank h).mp hi⟩

theorem criterion [NeZero b] [Fintype V] :
    n.g.Disk n.boundary ↔
      (finrank ℚ n.C + Nat.card V = finrank ℚ n.A + 1) ∧ (∀ c : n.C, n.Follows c.val) := by
  rw [disk_iff]
  apply and_congr_left'
  have hh := surj_iff (U := n.C) (W := LinearMap.ker n.B) n.D n.D_injective
  rw [hh, ← n.B.finrank_range_add_finrank_ker,
    LinearMap.range_eq_top.mpr n.B_surjective, finrank_top, finrank_pi,
    Nat.card_eq_fintype_card]
  rw [Nat.add_comm (finrank ℚ n.C), Nat.add_assoc, Nat.add_right_inj]

theorem finrank_restrict [Fintype V] (S : Submodule ℚ (Dart V → ℚ)) (P : Dart V → Prop)
    (h : Bijective (fun c : S => fun d : Subtype P => c.val d.val)) :
    finrank ℚ S = Nat.card (Subtype P) := by
  let f : S →ₗ[ℚ] (Subtype P → ℚ) := {
    toFun := fun c d => c.val d.val
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
  }
  rw [(LinearEquiv.ofBijective f h).finrank_eq, finrank_pi, Nat.card_eq_fintype_card]

theorem finrank_A [Fintype V] {K : Type} [LinearOrder K]
    (key : Dart V → K) (hi : Injective key) (P : Dart V → Prop)
    (hp : ∀ d, P d ↔ d ∈ n.boundary ∨ key d < key (n.g.flip d)) :
    finrank ℚ n.A = Nat.card (Subtype P) := by
  rw [finrank_restrict n.A P]
  constructor
  · intro x y e
    have h d (hd : P d) : x.val d = y.val d := congrFun e ⟨d,hd⟩
    ext d
    by_cases hd : d ∈ n.boundary
    · exact h d ((hp d).mpr (.inl hd))
    rcases lt_trichotomy (key d) (key (n.g.flip d)) with hlt|he|hgt
    · exact h d ((hp d).mpr (.inr hlt))
    · have zero (z : n.A) : z.val d = 0 := neg_eq_self.mp (by rw [← z.property _ hd, ← hi he])
      rw [zero, zero]
    · rw [← neg_inj, ← x.property d hd, ← y.property d hd]
      apply h; rw [hp, flip_flip]; exact .inr hgt
  · intro f
    let x d := if h : P d then f ⟨d,h⟩ else
      if h : P (n.g.flip d) then -f ⟨_,h⟩ else 0
    refine ⟨⟨x,?_⟩, ?_⟩
    · intro d hd
      simp only [x, flip_flip]
      have : P d → ¬ P (n.g.flip d) := by
        simp [hp, hd, n.other hd]
        exact fun h => h.le
      by_cases h : P d
      · rw [dite_eq_right (this h), dite_eq_left h, dite_eq_left h]
      · rw [dite_eq_right h, dite_eq_right h]
        split <;> simp
    · funext d
      exact dite_eq_left d.property

end Net

/-! ## Certifying cut-face roots

For a permutation of a finite set, with marked places to cut after, assign
labels canonically determining whether each node is the root of its run
(last element for a chain, minimum key for a cycle). Label also carries
the mark at the end of the run, if any. The check is local along the permutation.
-/

structure Runs (D : Type) (M b : ℕ) where
  perm : Equiv.Perm D
  mark : D → Option (Fin b)
  key : D → Fin M
  inj : Injective key
  priority : ∀ d e, mark d ≠ none → mark e = none → key d ≤ key e

namespace Runs

abbrev Label (M b : ℕ) := Fin M × Fin M × Option (Fin b)

variable {D : Type} {M b : ℕ} (r : Runs D M b)

/-- Current label must have matching distance (or be the root);
root-key and end-mark are constant along the run. -/
structure Check (key : Fin M) (mark : Option (Fin b)) (l l' : Label M b) : Prop where
  le : l.1 ≤ key
  here : l.1 = key → l.2.1.val = 0 ∧ l.2.2 = mark
  there : l.1 ≠ key → mark = none ∧ l.2.1.val = l'.2.1.val + 1
  carry : mark = none → l'.1 = l.1 ∧ l'.2.2 = l.2.2

include r in theorem finite : _root_.Finite D := Finite.of_injective _ r.inj

def step (d : D) := if r.mark d = none then r.perm d else d

def orbit (d : D) : Set D := Set.range fun n => r.step^[n] d
theorem orbit_self (d : D) : d ∈ r.orbit d := ⟨0,rfl⟩

theorem best (d : D) : ∃ e ∈ r.orbit d, ∀ f ∈ r.orbit d, r.key e ≤ r.key f := by
  have := r.finite
  exact Set.exists_min_image _ r.key (Set.toFinite _) ⟨d,r.orbit_self d⟩

def root (d : D) := (r.best d).choose

theorem mem (d : D) : ∃ i, r.step^[i] d = r.root d := (r.best d).choose_spec.1

theorem optimal (d e : D) (h : e ∈ r.orbit d) : r.key (r.root d) ≤ r.key e :=
  (r.best d).choose_spec.2 e h

theorem next_le (d : D) : r.key (r.root (r.step d)) ≤ r.key d := by
  have := r.finite
  by_cases hd : r.mark d = none
  swap
  · simpa [step,hd] using r.optimal _ _ (r.orbit_self d)
  let S := r.orbit (r.step d)
  by_cases h : ∃ e ∈ S, r.mark e ≠ none
  · obtain ⟨e,hem,he⟩ := h
    exact (r.optimal _ e hem).trans (r.priority e d he hd)
  have closed : Set.MapsTo r.perm S S := by
    rintro _ ⟨i,rfl⟩
    have m := not_not.mp fun ne => h ⟨_,⟨i,rfl⟩,ne⟩
    exact ⟨i+1, (iterate_succ_apply' ..).trans (ite_eq_left m)⟩
  have hs := ((Set.toFinite S).injOn_iff_bijOn_of_mapsTo closed).mp r.perm.injective.injOn
  obtain ⟨e,he,h⟩ := hs.surjOn (r.orbit_self (r.step d))
  exact r.optimal _ _ (show d ∈ S from (r.perm.injective (by simpa [step,hd] using h)) ▸ he)

theorem root_step (d : D) : r.root (r.step d) = r.root d := by
  apply r.inj
  apply le_antisymm
  · obtain ⟨_|i,hi⟩ := r.mem d
    · exact (r.next_le d).trans_eq (congrArg _ hi)
    · exact r.optimal _ _ ⟨i,hi⟩
  · obtain ⟨i,hi⟩ := r.mem (r.step d)
    exact r.optimal _ _ ⟨i+1, hi⟩
theorem root_next (d : D) (hd : r.mark d = none) : r.root (r.perm d) = r.root d := by
  simpa [step,hd] using r.root_step d

theorem root_stop (d : D) (hd : r.mark d ≠ none) : r.root d = d := by
  obtain ⟨i,hi⟩ := r.mem d
  exact hi.symm.trans (iterate_fixed (show r.step d = d by simp [step,hd]) i)

theorem invariant {α : Type} (f : D → α) (hf : ∀ d, r.mark d = none → f (r.perm d) = f d) (d : D) :
    f (r.root d) = f d := by
  have he : f ∘ r.step = f := funext fun x => by
    by_cases h : r.mark x = none <;> simp [step,h,hf]
  obtain ⟨i,hi⟩ := r.mem d
  rw [← hi]
  exact congrFun (iterate_invariant he i) d

theorem root_root (d : D) : r.root (r.root d) = r.root d := r.invariant r.root r.root_next d

def distance (d : D) := Nat.find (r.mem d)

theorem distance_step (d : D) (hd : r.root d ≠ d) : r.distance d = r.distance (r.step d) + 1 := by
  refine (Nat.find_eq_iff _).mpr ⟨(Nat.find_spec (r.mem (r.step d))).trans (r.root_step d), ?_⟩
  rintro (_|i) hi h
  · exact hd h.symm
  exact Nat.find_min (r.mem (r.step d)) (Nat.lt_of_succ_lt_succ hi) (h.trans (r.root_step d).symm)

theorem bounded (d : D) : r.distance d < M := by
  let f (i : Fin (r.distance d+1)) := r.step^[i.val] d
  have inj : Injective f := by
    intro i j e
    wlog h : i ≤ j generalizing i j
    · exact (this e.symm (le_of_not_ge h)).symm
    have hle : r.distance d ≤ r.distance d - j.val + i.val := by
      refine Nat.find_min' (r.mem d) ?_
      rw [iterate_add_apply, show r.step^[i.val] d = r.step^[j.val] d from e,
        ← iterate_add_apply, Nat.sub_add_cancel (Nat.le_of_lt_succ j.isLt)]
      exact Nat.find_spec (r.mem d)
    apply Fin.ext
    refine Nat.le_antisymm h (Nat.le_of_add_le_add_left (a := r.distance d - j.val) ?_)
    exact (Nat.sub_add_cancel (Nat.le_of_lt_succ j.isLt)).le.trans hle
  rw [Nat.lt_iff_add_one_le]
  simpa only [Nat.card_fin] using Nat.card_le_card_of_injective _ (r.inj.comp inj)

def label (d : D) : Label M b := (r.key (r.root d), ⟨r.distance d,r.bounded d⟩, r.mark (r.root d))
theorem valid (d : D) : Check (r.key d) (r.mark d) (r.label d) (r.label (r.perm d)) := by
  unfold label
  constructor
  · exact r.optimal _ _ (r.orbit_self d)
  · intro e
    have he := r.inj (show r.key (r.root d) = r.key d from e)
    exact ⟨(Nat.find_eq_zero _).mpr he.symm, congrArg _ he⟩
  · intro e
    have he : r.root d ≠ d := fun h => e (congrArg _ h)
    have hm : r.mark d = none := by_contra fun h => he (r.root_stop d h)
    exact ⟨hm, by simpa [step,hm] using r.distance_step d he⟩
  · intro hm; simp [r.root_next d hm]

theorem unique (l : D → Label M b) (h : ∀ d, Check (r.key d) (r.mark d) (l d) (l (r.perm d))) :
    l = r.label := by
  have hs := r.valid
  have key_le (d : D) : (l d).1 ≤ r.key (r.root d) := by
    simpa [← r.invariant (fun x => (l x).1) (fun x e => ((h x).carry e).1) d] using (h _).le
  funext d
  induction d using (measure (fun d => (l d).2.1.val)).wf.induction with
  | h d ih =>
    by_cases e : (l d).1 = r.key d
    · have he : (l d).1 = (r.label d).1 := le_antisymm (key_le d) ((hs d).le.trans_eq e.symm)
      obtain ⟨k,f⟩ := (h d).here e
      obtain ⟨k',f'⟩ := (hs d).here (he.symm.trans e)
      exact Prod.ext he (Prod.ext (Fin.ext (k.trans k'.symm)) (f.trans f'.symm))
    · obtain ⟨m,k⟩ := (h d).there e
      have eq := ih (r.perm d) (Nat.lt_of_succ_le k.symm.le)
      have he : (l d).1 = (r.label d).1 := by rw [← ((h d).carry m).1, ← ((hs d).carry m).1,eq]
      have k' := ((hs d).there (by rwa [← he])).2
      exact Prod.ext he (Prod.ext (Fin.ext (by rw [k,k',eq]))
        (by rw [← ((h d).carry m).2, ← ((hs d).carry m).2,eq]))

theorem at_root (d : D) : (r.label d).1 = r.key d ↔ r.root d = d := r.inj.eq_iff

variable [NeZero b]

def Ordered : Prop := ∀ d i, r.mark d = some i → (r.label (r.perm d)).2.2 = some (i+1)

theorem Ordered.each {r : Runs D M b} (h : r.Ordered) (h₀ : ∃! d, r.mark d = some 0)
    (i : Fin b) : ∃! d, r.mark d = some i := by
  have := r.finite
  let := Fintype.ofFinite D
  let w (i : Fin b) (d : D) : ℕ := if r.mark d = some i then 1 else 0
  have hs (j : Fin b) : (∃! d, r.mark d = some j) ↔ ∑ d, w j d = 1 := by
    simp [w, Finset.card_eq_one_iff_existsUnique]
  refine cycle_induction (P := fun i => ∃! d, r.mark d = some i) h₀ ?_ i
  intro j hj
  let g d := w (j+1) (r.root d)
  have he (d : D) : w (j+1) d + g (r.perm d) = w j d + g d := by
    cases e : r.mark d with
    | none => simp [g,w,e,r.root_next d e]
    | some k =>
      have next : r.mark (r.root (r.perm d)) = some (k+1) := h d k e
      simp [g,w,e,r.root_stop d (by simp [e]),next,add_comm]
  rw [hs] at hj ⊢
  have sum := Finset.sum_congr (s₁ := Finset.univ) rfl (fun d _ => he d)
  simpa [Finset.sum_add_distrib, Equiv.sum_comp r.perm, hj] using sum
end Runs

namespace Net

variable {M b : ℕ} (n : Net V b) (r : Runs (Dart V) M b)
    (perm : r.perm = face n.g) (mark : ∀ d i, r.mark d = some i ↔ d = n.t i)

include mark

theorem marked (d : Dart V) : d ∈ n.boundary ↔ r.mark d ≠ none := by
  simp only [boundary, List.mem_ofFn, Option.ne_none_iff_exists', mark, eq_comm]

include perm

theorem mem_C (c : Dart V → ℚ) : c ∈ n.C ↔ ∀ d, c (r.root d) = c d := by
  constructor
  · intro hc
    apply r.invariant
    intro d hd
    simpa only [perm] using hc d (by simp [n.marked r mark,hd])
  · intro hc d hd
    have : r.mark d = none := by simpa [n.marked r mark] using hd
    rw [← perm, ← hc (r.perm d), r.root_next d this, hc]

theorem finrank_C [Fintype V] : finrank ℚ n.C = Nat.card {d // r.root d = d} := by
  apply finrank_restrict
  constructor
  · intro c c' e
    ext d
    rw [← (n.mem_C r perm mark _).mp c.property d, ← (n.mem_C r perm mark _).mp c'.property d]
    exact congrFun e ⟨_, r.root_root _⟩
  · intro f
    let c d := f ⟨r.root d, r.root_root d⟩
    have hc : c ∈ n.C :=
      (n.mem_C r perm mark _).mpr fun d => congrArg f (Subtype.ext (r.root_root d))
    exact ⟨⟨c,hc⟩, funext fun d => congrArg f (Subtype.ext d.property)⟩

variable [NeZero b]

theorem follows_iff : (∀ c : n.C, n.Follows c.val) ↔ r.Ordered := by
  constructor
  · intro h d i hi
    obtain rfl := (mark d i).mp hi
    change r.mark (r.root _) = _
    rw [mark]
    let c (d : Dart V) : ℚ := if r.root d = n.t (i+1) then 1 else 0
    have hc : c ∈ n.C := by rw [n.mem_C r perm mark]; simp [c,r.root_root]
    have he : c (r.perm (n.t i)) = c (n.t (i+1)) := by rw [perm]; exact h ⟨c,hc⟩ i
    have k : r.root (n.t (i+1)) = n.t (i+1) := r.root_stop _ ((n.marked r mark _).mp (n.mem _))
    simpa [c,k] using he
  · intro h c i
    have e : r.root (r.perm (n.t i)) = n.t (i+1) := (mark _ _).mp (h _ i ((mark _ i).mpr rfl))
    rw [← perm, ← e, (n.mem_C r perm mark _).mp c.property]

theorem criterion_runs [Fintype V] :
    n.g.Disk n.boundary ↔
      (Nat.card {d // r.root d = d} + Nat.card V =
       Nat.card {d // r.mark d ≠ none ∨ r.key d < r.key (n.g.flip d)} + 1) ∧
      r.Ordered := by
  rw [criterion, n.finrank_C r perm mark, n.follows_iff r perm mark,
    n.finrank_A r.key r.inj (fun d => r.mark d ≠ none ∨ r.key d < r.key (n.g.flip d))]
  simp [n.marked r mark]

end Net

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler
