-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.DiskBasic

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

noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler
open Function Module
open scoped Classical
section Prefix
variable {n : ℕ}
theorem cycle_induction [NeZero n] {P : Fin n → Prop} (base : P 0)
    (step : ∀ i, P i → P (i+1)) i : P i := by
  obtain _|n := n
  exact Fin.elim0 i
  exact Fin.induction base (fun j => by simpa  using step j.castSucc) i

/-- A single linear choice of potential works for all balanced inputs. -/
theorem linear_potential [NeZero n] {X : Type} [AddCommMonoid X] [Module ℚ X]
    (z : Fin n → X →ₗ[ℚ] ℚ) :
    ∃ c : Fin n → X →ₗ[ℚ] ℚ, ∀ x, ∑ i, z i x = 0 → ∀ i, c (i+1) x - c i x = z i x := by
  obtain _|n := n
  exact (NeZero.ne 0 rfl).elim
  let c : Fin _ → X →ₗ[ℚ] ℚ := Fin.induction 0 fun i r => r + z i.castSucc
  use c
  intro x h
  have aux (i : Fin n) : c (i.castSucc+1) x - c i.castSucc x = z i.castSucc x
  simp [c, Fin.coeSucc_eq_succ]
  refine Fin.lastCases ?_ aux
  have : ∑ i, (c (i+1) x - c i x) = ∑ i, z i x
  rw [Finset.sum_sub_distrib, h]
  exact sub_eq_zero.mpr <| Equiv.sum_comp (Equiv.addRight 1) fun i => c i x
  grind [Fin.sum_univ_castSucc]

theorem potential_exists [NeZero n] (x : Fin n → ℚ) (h : ∑ i, x i = 0) :
    ∃ c : Fin n → ℚ, ∀ i, c (i+1) - c i = x i := by
  obtain ⟨c,hc⟩ := linear_potential (LinearMap.proj : Fin n → (Fin n → ℚ) →ₗ[ℚ] ℚ)
  use fun i => c i x, hc x h

theorem area_aux (x y c : Fin _ → ℚ)
    (hc : ∀ i : Fin n, c i.succ - c i.castSucc = x i.castSucc) :
    area (List.ofFn fun i => (x i, y i)) +
      (2*c 0 + ∑ i, x i) * ∑ i, y i =
      ∑ i, (2*c i + x i) * y i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ht := ih (x ∘ Fin.succ) (y ∘ Fin.succ) (c ∘ Fin.succ) fun i => hc i.succ
    have hs : c _ - c 0 = x 0 := hc 0
    rw [List.ofFn_succ, area_cons, List.sum_ofFn,
      Fin.sum_univ_succ x, Fin.sum_univ_succ y,
      Fin.sum_univ_succ fun i => (2*c i + x i)*y i]
    grind [wedge, Prod.fst_sum, Prod.snd_sum]

theorem area_formula [NeZero n] (x y c : Fin n → ℚ)
    (hc : ∀ i, c (i+1) - c i = x i) (hy : ∑ i, y i = 0) :
    area (List.ofFn fun i => (x i, y i)) = ∑ i, (2*c i + x i) * y i := by
  obtain _|n := n
  exact (NeZero.ne 0 rfl).elim
  simpa [hy] using area_aux x y c fun i => by simpa  using hc i.castSucc
end Prefix

variable {V : Type}
def rot : Equiv.Perm <| Dart V := (Equiv.refl V).prodCongr <| Equiv.addRight 1
theorem rot_apply (d : Dart V) : rot d = (d.1,d.2+1) := rfl
def face (G : Map V) : Equiv.Perm <| Dart V := G.involutive.toPerm.trans rot
theorem face_apply G (d : Dart V) : face G d = rot (G.flip d) := rfl
structure Net V b where
  g : Map V
  t : Fin b → Dart V
  inj : Injective t
  fixed : ∀ i, g.flip (t i) = t i
  conn : g.Preconn

namespace Net
variable {b : ℕ} (n : Net V b)
def boundary  := List.ofFn n.t
theorem mem i : n.t i ∈ n.boundary := by simp [boundary]
theorem nodup : n.boundary.Nodup := List.nodup_ofFn.mpr n.inj
theorem fixed_of_mem d (hd : d ∈ n.boundary) : n.g.flip d = d := by
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hd
  exact n.fixed i

theorem other {d } (hd : d ∉ n.boundary) : n.g.flip d ∉ n.boundary :=
  by
  intro he
  apply hd
  rwa [← n.g.flip_flip d, n.fixed_of_mem _ he]
def A : Submodule ℚ <| Dart V → ℚ where
  carrier := {x | ∀ d ∉ n.boundary, x (n.g.flip d) = -x d}
  add_mem' hx hy := fun d hd => by
    simp only [Pi.add_apply, hx d hd, hy d hd, neg_add]
  zero_mem' := fun _ _ => by simp
  smul_mem' r _ hx := fun d hd => by simp [hx d hd]

def B : n.A →ₗ[ℚ] V → ℚ where
  toFun x v := ∑ p, x.val (v,p)
  map_add' _ _ := by ext; simp [Finset.sum_add_distrib]
  map_smul' _ _ := by ext; simp [Finset.mul_sum]

theorem flow_iff x : n.g.Flow n.boundary x.val ↔ n.B x = 0 :=
  ⟨fun h => funext h.sum, fun h => ⟨congrFun h, x.property⟩⟩
def C : Submodule ℚ <| Dart V → ℚ where
  carrier := {c | ∀ d ∉ n.boundary, c (face n.g d) = c d}
  add_mem' hx hy := fun d hd => by simp [hx d hd, hy d hd]
  zero_mem' := fun _ _ => rfl
  smul_mem' r _ hx := fun d hd => by simp [hx d hd]

theorem cross (c : n.C) {d } (hd : d ∉ n.boundary) :
    c.val (rot d) = c.val (n.g.flip d) := by simpa [face_apply] using c.property _ <| n.other hd
def deriv (c : Dart V → ℚ) (d : Dart V)  := c (rot d) - c d
theorem flow_deriv (c : n.C) : n.g.Flow n.boundary <| deriv c.val := by
  constructor
  intro v
  unfold deriv
  simp
  exact sub_eq_zero.mpr <| Equiv.sum_comp _ fun p => c.val _
  intro d hd
  have h : c.val (rot <| n.g.flip d) = c.val d := c.property d hd
  simp [deriv, h, n.cross c hd]

def toFlow {x : Dart V → ℚ} (hx : n.g.Flow n.boundary x) : LinearMap.ker n.B :=
  ⟨.mk x hx.neg, (n.flow_iff _).mp hx⟩
def D [NeZero b] : n.C →ₗ[ℚ] LinearMap.ker n.B × ℚ where
  toFun c := (n.toFlow <| n.flow_deriv c, c.val <| n.t 0)
  map_add' x y := Prod.ext (Subtype.ext <| Subtype.ext <| funext fun d =>
    show deriv .. = deriv .. + deriv .. by
      simp [deriv, add_sub_add_comm]) rfl
  map_smul' r x := Prod.ext (Subtype.ext <| Subtype.ext <| funext fun d =>
    show deriv .. = r • deriv .. by simp [deriv, mul_sub]) rfl

theorem D_injective [NeZero b] : Injective n.D := by
  rw [injective_iff_map_eq_zero]
  intro c hc
  have h₀ : c.val _ = 0 := congrArg Prod.snd hc
  have h d  :=
    sub_eq_zero.mp <| congrArg (fun p => p.1.val.val d) hc
  have hp' v : ∀ p , c.val (v,p) = c.val (v,0)
  exact cycle_induction rfl fun p => (h _).trans
  have hp d : c.val d = c.val _ := hp' ..
  refine Subtype.ext <| funext fun d => ?_
  change c.val d = 0
  rw [← h₀, hp d, hp <| n.t 0]
  apply (n.conn ..).const fun v => c.val (v,0)
  intro d
  by_cases hd : d ∈ n.boundary
  rw [n.fixed_of_mem d hd]
  rw [← hp d, ← hp _, ← n.cross c hd, h]

def single {α : Type} (a i : α) : ℚ :=
  if i = a then 1 else 0
theorem sum_single_port (d : Dart V) v : ∑ p, single d (v,p) = single d.1 v := by
  obtain ⟨w,q⟩ := d
  by_cases h : v = w <;> simp [single, h]

def endSpike (i : Fin b) : n.A := by
  use single <| n.t i
  intro d hd
  have h : d ≠ n.t i
  rintro rfl; exact hd <| n.mem i
  have k : n.g.flip d ≠ n.t i := fun e => n.other hd <| e.symm ▸ n.mem i
  simp [single,h,k]

theorem B_endSpike i :
    n.B (n.endSpike i) = single (n.t i).1 := funext <| sum_single_port _
def spike (d : Dart V) : n.A := by
  use single d - single (n.g.flip d)
  intro p _
  simp [single, n.g.involutive.injective.eq_iff,
    n.g.involutive.eq_iff]
  split_ifs <;> rfl

theorem B_spike d : n.B (n.spike d) = single d.1 - single (n.g.flip d).1 := by
  ext 
  simp [B, spike, Finset.sum_sub_distrib, sum_single_port]
theorem range_single [NeZero b] v : ∃ z, n.B z = single v := by
  apply (n.conn (n.t 0).1 v).induct  ⟨_, n.B_endSpike _⟩
  rintro w p ⟨z,hz⟩
  use z - n.spike (w,p)
  rw [map_sub, hz, B_spike]; simp

theorem B_surjective [Fintype V] [NeZero b] : Surjective n.B := by
  choose z hz using n.range_single
  intro f
  use ∑ v, f v • z v
  ext
  simp [map_sum, hz, single]

section Area
variable [Fintype V]
theorem totalFormula {G : Map V} {l }
    x y c (hc : deriv c = x) (hy : G.Flow l y) :
    totalArea (pair x y) = ∑ d, (2*c d + x d)*y d := by
  rw [totalArea_eq, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro v _
  simpa [vertexArea] using area_formula _ _ (fun p => c _)
    (fun p => congrFun hc (v,p)) <| hy.sum v

theorem boundarySum {y : Dart V → ℚ} (hy : n.g.Flow n.boundary y) : ∑ i, y (n.t i) = 0 := by
  simpa [boundary, List.sum_ofFn] using hy.boundary_sum n.nodup n.fixed_of_mem

theorem outerFormula [NeZero b] (x y : Dart V → ℚ) (z : Fin b → ℚ)
    (hz : ∀ i, z (i+1) - z i = x (n.t i)) (hy : n.g.Flow n.boundary y) :
    area (n.boundary.map fun d => (x d,y d)) = ∑ i, (2*z i + x (n.t i))*y (n.t i) := by
  rw [boundary, List.map_ofFn]
  exact area_formula _ _ _ hz <| n.boundarySum hy

def discrepancy (a : Dart V → ℚ) (w : Fin b → ℚ) : n.A →ₗ[ℚ] ℚ where
  toFun y := ∑ d, a d * y.val d - ∑ i, w i * y.val (n.t i)
  map_add' _ _ := by simp [mul_add, Finset.sum_add_distrib]; ring
  map_smul' r _ := by simp [mul_left_comm .., mul_sub, Finset.mul_sum]

variable [NeZero b]
theorem exact_discrepancy a w
    (h : ∀ y, n.B y = 0 → n.discrepancy a w y = 0) :
    ∃ s : V → ℚ, (∀ i, a (n.t i) - w i = s (n.t i).1) ∧
      ∀ d, a d - a (n.g.flip d) = s d.1 - s (n.g.flip d).1 := by
  have k y z (e : n.B y = n.B z) : n.discrepancy a w y = n.discrepancy a w z
  rw [← sub_eq_zero, ← map_sub]; exact h _ <| by simp [e]
  choose u hu using n.range_single
  use fun v => n.discrepancy a w <| u v
  constructor
  intro i
  have e := k _ (u (n.t i).1) <| by rw [B_endSpike, hu]
  simpa [discrepancy, endSpike, single, n.inj.eq_iff] using e
  intro d
  have e := k _ (u d.1 - u (n.g.flip d).1) <| by rw [B_spike, map_sub, hu, hu]
  have eq j : n.t j = n.g.flip d ↔ n.t j = d
  rw [← n.g.involutive.eq_iff, n.fixed]
  simp at e
  simpa [discrepancy, spike, single, eq, mul_sub] using e

def Follows (c : Dart V → ℚ) := ∀ i, c (face n.g <| n.t i) = c (n.t <| i+1)
theorem integrate (h : n.g.Disk n.boundary) x (hx : n.g.Flow n.boundary x) r :
    ∃ c : n.C, deriv c.val = x ∧ c.val (n.t 0) = r ∧ n.Follows c.val := by
  obtain ⟨c, hc⟩ : ∃ c, deriv c = x
  choose p hp using fun v => potential_exists _ <| hx.sum v
  use fun d => p d.1 d.2, funext fun d => hp ..
  have hc' d : c _ - c d = x d := congrFun hc d
  obtain ⟨z,hz⟩ := potential_exists _ <| n.boundarySum hx
  let a d := 2*c d + x d
  let w i := 2*z i + x (n.t i)
  have hd y (hy' : n.B y = 0)  := by
    have hy := (n.flow_iff y).mpr hy'
    exact sub_eq_zero.mpr <| (totalFormula _ _ _ hc hy).symm.trans <|
      (h _ <| hx.pair hy).trans <| n.outerFormula _ _ _ hz hy
  obtain ⟨s, hs, he⟩ := n.exact_discrepancy a w hd
  let c' d := c d - s d.1/2 + r-z 0
  have mem : c' ∈ n.C
  intro d hnot
  rw [face_apply]
  have hr (d : Dart V) : (rot d).1 = d.1 := rfl
  simp only [c', hr]
  linear_combination hc' (n.g.flip d) - he d / 2 + hx.neg d hnot / 2
  have trace i : c' (n.t i) = z i + r-z 0
  linear_combination hs i / 2
  have gradient d : c' (rot d) - c' d = x d
  simpa [c', rot_apply] using hc' d
  use .mk c' mem, funext gradient
  constructor
  grind
  intro i
  rw [face_apply, n.fixed]
  linear_combination gradient _ + trace i - trace _ - hz i

theorem integrated_area (c : n.C) (hf : n.Follows c.val)
    {y } (hy : n.g.Flow n.boundary y) :
    totalArea (pair (deriv c.val) y) = area (n.boundary.map <| pair (deriv c.val) y) := by
  let z i := c.val <| n.t i
  have hz i : z (i+1) - z i = deriv c.val (n.t i)
  simp [z, ← hf i, face_apply, n.fixed, deriv]
  rw [totalFormula _ _ _ rfl hy, n.outerFormula _ _ _ hz hy]
  let f d := (2*c.val d + deriv c.val d)*y d
  have hn d (hd : d ∉ n.boundary) : f (n.g.flip d) = - f d
  have h : c.val (rot <| n.g.flip d) = c.val d := c.property d hd
  simp only [f, hy.neg d hd, deriv, h, n.cross c hd]
  ring
  have hs := sum_boundary_eq n.nodup n.fixed_of_mem hn
  rw [← Fintype.sum_prod_type, boundary, List.map_ofFn, List.sum_ofFn] at hs
  exact hs.symm

theorem disk_iff : n.g.Disk n.boundary ↔ Surjective n.D ∧ ∀ c : n.C, n.Follows c.val := by
  constructor
  intro h
  have g p : ∃ c, n.D c = p ∧ n.Follows c.val
  obtain ⟨c,h₁,h₂,h₃⟩ := n.integrate h _ ((n.flow_iff p.1.val).mpr p.1.property) p.2
  use c, Prod.ext (Subtype.ext <| Subtype.ext h₁) h₂
  refine ⟨fun p => ?_, fun c => ?_⟩
  obtain ⟨c,hc,_⟩ := g p; use c
  obtain ⟨c',hc',hf⟩ := g <| n.D c
  rwa [← n.D_injective hc']
  rintro ⟨hs,hf⟩ u hu
  obtain ⟨c,hc⟩ := hs (n.toFlow (⟨fun v => by rw [← Prod.fst_sum,hu.sum]; rfl, fun d hd => congrArg
    Prod.fst <| hu.neg d hd⟩ : n.g.Flow n.boundary fun d => (u d).1),0)
  have e : deriv c.val = fun d => (u d).1 := congrArg (fun p => p.1.val.val) hc
  simpa  [e] using n.integrated_area c (hf c) ⟨fun v => by rw [← Prod.snd_sum,hu.sum]; rfl, fun d hd
    => congrArg Prod.snd <| hu.neg d hd⟩
end Area

theorem surj_iff {U W : Type} [AddCommGroup U] [AddCommGroup W]
    [Module ℚ U] [Module ℚ W] [FiniteDimensional ℚ U] [FiniteDimensional ℚ W]
    (f : U →ₗ[ℚ] W × ℚ) (hi : Injective f) : Surjective f ↔ finrank ℚ U = finrank ℚ W + 1 := by
  rw [← finrank_self ℚ, ← finrank_prod]
  use fun h => (LinearEquiv.ofBijective f ⟨hi,h⟩).finrank_eq, fun h =>
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank h).mp hi

theorem criterion [NeZero b] [Fintype V] :
    n.g.Disk n.boundary ↔
      finrank ℚ n.C + Nat.card V = finrank ℚ n.A + 1 ∧ ∀ c : n.C, n.Follows c.val := by
  rw [disk_iff]
  apply and_congr_left'
  have hh := surj_iff  (W := LinearMap.ker n.B) n.D n.D_injective
  rw [hh, ← n.B.finrank_range_add_finrank_ker,
    LinearMap.range_eq_top.mpr n.B_surjective, finrank_top, finrank_pi,
    Nat.card_eq_fintype_card]
  omega

theorem finrank_restrict [Fintype V] (S : Submodule ℚ <| Dart V → ℚ) P
    (h : Bijective fun c : S => fun d : Subtype P => c.val d.val) :
    finrank ℚ S = Nat.card (Subtype P) := by
  rw [(LinearEquiv.ofBijective ({
    toFun := fun c d => c.val d.val
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
  } : S →ₗ[ℚ] Subtype P → ℚ) h).finrank_eq, finrank_pi, Nat.card_eq_fintype_card]

theorem finrank_A [Fintype V] {K : Type} [LinearOrder K]
    (key : Dart V → K) (hi : Injective key) P
    (hp : ∀ d, P d ↔ d ∈ n.boundary ∨ key d < key (n.g.flip d)) :
    finrank ℚ n.A = Nat.card (Subtype P) := by
  rw [finrank_restrict ..]
  constructor
  intro x y e
  have h d hd  := congrFun e ⟨d,hd⟩
  ext d
  by_cases hd : d ∈ n.boundary
  exact h d <| (hp d).mpr <| .inl hd
  rcases lt_trichotomy _ <| key _ with hlt|he|hgt
  exact h d <| (hp d).mpr <| .inr hlt
  have zero (z : n.A)  := neg_eq_self.mp <| by rw [← z.property _ hd, ← hi he]
  rw [zero, zero]
  rw [← neg_inj, ← x.property d hd, ← y.property d hd]
  apply h; rw [hp, flip_flip]; exact .inr hgt
  intro f
  let x d := if h : P d then f ⟨d,h⟩ else
    if h : P <| n.g.flip d then -f ⟨_,h⟩ else 0
  refine ⟨⟨x,?_⟩, ?_⟩
  intro d hd
  simp  [x, flip_flip]
  have : P d → ¬ P (n.g.flip d)
  simp [hp, hd, n.other hd]
  exact fun h => h.le
  split_ifs <;> simp_all
  grind
end Net

/-! ## Certifying cut-face roots

For a permutation of a finite set, with marked places to cut after, assign
labels canonically determining whether each node is the root of its run
(last element for a chain, minimum key for a cycle). Label also carries
the mark at the end of the run, if any. The check is local along the permutation.
-/

structure Runs (D : Type) M b where
  perm : Equiv.Perm D
  mark : D → Option (Fin b)
  key : D → Fin M
  inj : Injective key
  priority : ∀ d e, mark d ≠ none → mark e = none → key d ≤ key e

namespace Runs
abbrev Label M b := Fin M × Fin M × Option (Fin b)

variable {D : Type} {M b : ℕ} (r : Runs D M b)
/-- Current label must have matching distance (or be the root);
root-key and end-mark are constant along the run. -/
structure Check key mark (l l' : Label M b)  where
  le : l.1 ≤ key
  here : l.1 = key → l.2.1.val = 0 ∧ l.2.2 = mark
  there : l.1 ≠ key → mark = none ∧ l.2.1.val = l'.2.1.val + 1
  carry : mark = none → l'.1 = l.1 ∧ l'.2.2 = l.2.2

include r in theorem finite : _root_.Finite D := Finite.of_injective _ r.inj
def step d := if r.mark d = none then r.perm d else d
def orbit (d : D)  := Set.range fun n => r.step^[n] d
theorem orbit_self d : d ∈ r.orbit d := .intro 0 rfl
theorem best d : ∃ e ∈ r.orbit d, ∀ f ∈ r.orbit d, r.key e ≤ r.key f := by
  have := r.finite
  exact Set.exists_min_image _ r.key (Set.toFinite _) ⟨d,r.orbit_self d⟩

def root d := (r.best d).choose
theorem mem d : ∃ i, r.step^[i] d = r.root d := (r.best d).choose_spec.1
theorem optimal d e (h : e ∈ r.orbit d) : r.key (r.root d) ≤ r.key e :=
  (r.best d).choose_spec.2 e h
theorem next_le d : r.key (r.root <| r.step d) ≤ r.key d := by
  have := r.finite
  by_cases hd : r.mark d = none
  swap
  simpa [step,hd] using r.optimal _ _ <| r.orbit_self d
  let S := r.orbit <| r.step d
  by_cases h : ∃ e ∈ S, r.mark e ≠ none
  obtain ⟨e,hem,he⟩ := h
  exact (r.optimal _ e hem).trans <| r.priority e d he hd
  obtain ⟨e,he,h⟩ := (((Set.toFinite S).injOn_iff_bijOn_of_mapsTo <| by
    rintro _ ⟨i,rfl⟩
    use i+1, (iterate_succ_apply' ..).trans <| ite_eq_left <| not_not.mp fun ne => h ⟨_,.intro i
      rfl,ne⟩).mp r.perm.injective.injOn).surjOn <| r.orbit_self _
  exact r.optimal _ _ <| show d ∈ S from r.perm.injective (by simpa [step,hd] using h) ▸ he

theorem root_step d : r.root (r.step d) = r.root d := by
  apply r.inj
  apply le_antisymm
  obtain ⟨_|i,hi⟩ := r.mem d
  exact (r.next_le d).trans_eq <| congrArg _ hi
  exact r.optimal _ _ ⟨i,hi⟩
  obtain ⟨i,hi⟩ := r.mem _
  exact r.optimal _ _ ⟨i+1, hi⟩
theorem root_next d (hd : r.mark d = none) : r.root (r.perm d) = r.root d := by
  simpa [step,hd] using r.root_step d

theorem root_stop d (hd : r.mark d ≠ none) : r.root d = d := by
  obtain ⟨i,hi⟩ := r.mem d
  exact hi.symm.trans <| iterate_fixed (by simp [step,hd]) i

theorem invariant {α : Type} (f : D → α) (hf : ∀ d, r.mark d = none → f (r.perm d) = f d) d :
    f (r.root d) = f d := by
  obtain ⟨i,hi⟩ := r.mem d
  exact hi ▸ congrFun (iterate_invariant (funext fun x => by
    by_cases h : r.mark x = none <;> simp [step,h,hf]) i) d

theorem root_root d : r.root (r.root d) = r.root d := r.invariant r.root r.root_next d
def distance d := Nat.find <| r.mem d
theorem distance_step d (hd : r.root d ≠ d) : r.distance d = r.distance (r.step d) + 1 := by
  refine (Nat.find_eq_iff _).mpr ⟨(Nat.find_spec <| r.mem _).trans <| r.root_step d, ?_⟩
  rintro (_|i) hi h
  exact hd h.symm
  exact Nat.find_min _ (Nat.lt_of_succ_lt_succ hi) <| h.trans (r.root_step d).symm

theorem bounded d : r.distance d < M := by
  let f (i : Fin <| r.distance d+1) := r.step^[i.val] d
  rw [Nat.lt_iff_add_one_le]
  simpa only [Nat.card_fin] using Nat.card_le_card_of_injective _ <| r.inj.comp (by
    intro i j e
    wlog h : i ≤ j generalizing i j
    exact (this e.symm <| le_of_not_ge h).symm
    have hle : r.distance d ≤ r.distance d - j.val + i.val
    apply Nat.find_min' _
    rw [iterate_add_apply, show r.step^[i.val] d = r.step^[j.val] d from e,
      ← iterate_add_apply, Nat.sub_add_cancel <| Nat.le_of_lt_succ j.isLt]
    exact Nat.find_spec <| r.mem d
    omega : Injective f)

def label (d : D) : Label M b := (r.key <| r.root d, ⟨_,r.bounded d⟩, r.mark <| r.root d)
theorem valid d : Check (r.key d) (r.mark d) (r.label d) <| r.label <| r.perm d := by
  unfold label
  constructor
  exact r.optimal _ _ <| r.orbit_self d
  intro e
  have he := r.inj <| e
  use (Nat.find_eq_zero _).mpr he.symm, congrArg _ he
  intro e
  have he : r.root d ≠ d := fun h => e <| congrArg _ h
  have hm  := by_contra fun h => he <| r.root_stop d h
  simpa [step,hm] using r.distance_step d he
  intro hm; simp [r.root_next d hm]

theorem unique l (h : ∀ d, Check (r.key d) (r.mark d) (l d) <| l <| r.perm d) :
    l = r.label := by
  have hs := r.valid
  have key_le d : (l d).1 ≤ r.key (r.root d)
  simpa [← r.invariant (fun x => (l x).1) (fun x e => ((h x).carry e).1) d] using (h _).le
  funext d
  induction d using (measure fun d => (l d).2.1.val).wf.induction with
  | h d ih =>
    by_cases e : (l d).1 = r.key d
    have he  := le_antisymm (key_le d) <| (hs d).le.trans_eq e.symm
    obtain ⟨k,f⟩ := (h d).here e
    obtain ⟨k',f'⟩ := (hs d).here <| he.symm.trans e
    exact Prod.ext he <| Prod.ext (Fin.ext <| k.trans k'.symm) <| f.trans f'.symm
    obtain ⟨m,k⟩ := (h d).there e
    have eq := ih _ <| show (l <| r.perm d).2.1.val < (l d).2.1.val by omega
    have he : (l d).1 = (r.label d).1
    rw [← ((h d).carry m).1, ← ((hs d).carry m).1,eq]
    exact Prod.ext he <| Prod.ext (Fin.ext <| by rw [k,((hs d).there <| by rwa [← he]).2,eq])
      <| by rw [← ((h d).carry m).2, ← ((hs d).carry m).2,eq]

theorem at_root d : (r.label d).1 = r.key d ↔ r.root d = d := r.inj.eq_iff

variable [NeZero b]
def Ordered  := ∀ d i, r.mark d = some i → (r.label <| r.perm d).2.2 = some (i+1)
theorem Ordered.each {r : Runs D M b} (h : r.Ordered) (h₀ : ∃! d, r.mark d = some 0)
    i : ∃! d, r.mark d = some i := by
  have := r.finite
  let := Fintype.ofFinite D
  let w i d  := if r.mark d = some i then 1 else 0
  have hs j : (∃! d, r.mark d = some j) ↔ ∑ d, w j d = 1
  simp [w, Finset.card_eq_one_iff_existsUnique]
  apply cycle_induction  h₀ _ i
  intro j hj
  let g d := w (j+1) <| r.root d
  have he d : w (j+1) d + g (r.perm d) = w j d + g d
  cases e : r.mark d with
  | none => simp [g,w,e,r.root_next ..]
  | some k =>
    have next : r.mark _ = some _ := h d k e
    simp [g,w,e,r.root_stop ..,next,add_comm]
  rw [hs] at hj ⊢
  simpa [Finset.sum_add_distrib, Equiv.sum_comp r.perm, hj] using Finset.sum_congr (s₁ :=
    Finset.univ) rfl fun d _ => he d
end Runs

namespace Net
variable {M b : ℕ} (n : Net V b) (r : Runs (Dart V) M b)
    (perm : r.perm = face n.g) (mark : ∀ d i, r.mark d = some i ↔ d = n.t i)

include mark
theorem marked d : d ∈ n.boundary ↔ r.mark d ≠ none := by
  simp only [boundary, List.mem_ofFn, Option.ne_none_iff_exists', mark, eq_comm]

include perm
theorem mem_C c : c ∈ n.C ↔ ∀ d, c (r.root d) = c d := by
  constructor
  intro hc
  apply r.invariant
  intro d hd
  simpa  [perm] using hc d <| by simp [n.marked r mark,hd]
  intro hc d hd
  rw [← perm, ← hc _, r.root_next d <| by simpa [n.marked r mark] using hd, hc]

theorem finrank_C [Fintype V] : finrank ℚ n.C = Nat.card {d // r.root d = d} := by
  apply finrank_restrict
  constructor
  intro c c' e
  ext d
  rw [← (n.mem_C r perm mark _).mp c.property d, ← (n.mem_C r perm mark _).mp c'.property d]
  exact congrFun e ⟨_, r.root_root _⟩
  intro f
  let c d := f ⟨_, r.root_root d⟩
  use ⟨c,(n.mem_C r perm mark _).mpr fun d => congrArg f <| Subtype.ext <| r.root_root d⟩, funext
    fun d => congrArg f <| Subtype.ext d.property

variable [NeZero b]
theorem follows_iff : (∀ c : n.C, n.Follows c.val) ↔ r.Ordered := by
  constructor
  intro h d i hi
  obtain rfl := (mark ..).mp hi
  change r.mark _ = _
  rw [mark]
  let c d : ℚ := if r.root d = n.t (i+1) then 1 else 0
  simpa [c,r.root_stop _ <| (n.marked r mark _).mp <| n.mem _] using (perm ▸ h ⟨c,by
    rw [n.mem_C r perm mark]; simp [c,r.root_root]⟩ i : )
  intro h c i
  rw [← perm, ← (mark ..).mp <| h _ i <| (mark ..).mpr rfl, (n.mem_C r perm mark _).mp c.property]

theorem criterion_runs [Fintype V] :
    n.g.Disk n.boundary ↔
      Nat.card {d // r.root d = d} + Nat.card V =
       Nat.card {d // r.mark d ≠ none ∨ r.key d < r.key (n.g.flip d)} + 1 ∧
      r.Ordered := by
  rw [criterion, n.finrank_C r perm mark, n.follows_iff r perm mark,
    n.finrank_A r.key r.inj _]
  simp [n.marked r mark]
end Net
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler
