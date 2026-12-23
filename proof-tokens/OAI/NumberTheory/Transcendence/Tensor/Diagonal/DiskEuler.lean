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
variable {n}
theorem cycle_induction [NeZero n] {«P» : Fin n → Prop} (base : «P» 0)
    (step : Q i «P» i → «P» u i) i : «P» i := by
  obtain _|n := n
  exact Fin.elim0 i
  exact Fin.induction base (by
    intro j
    simpa  using step j.castSucc) i

/-- A single linear choice of potential works for all balanced inputs. -/
theorem linear_potential [NeZero n] {«X» : Type} [AddCommMonoid «X»] [Module ℚ «X»]
    (z : Fin n → «X» →ₗ[ℚ] ℚ) :
    ∃ c : Fin n → «X» →ₗ[ℚ] ℚ, Q x S i z i x = 0 → Q i c u i x - c i x = z i x := by
  obtain _|n := n
  exact NeZero.ne 0 rfl |>.elim
  let c : Fin _ → «X» →ₗ[ℚ] ℚ := Fin.induction 0 μ i r r + z i.castSucc
  use c
  intro x h
  have aux (i : Fin n) : c u i.castSucc x - c i.castSucc x = z i.castSucc x
  simp [c, Fin.coeSucc_eq_succ]
  refine Fin.lastCases J aux
  have : S i (c u i x - c i x) = S i z i x
  rw [Finset.sum_sub_distrib, h]
  exact sub_eq_zero.mpr <| Equiv.sum_comp F Equiv.addRight 1 (c · x)
  grind [Fin.sum_univ_castSucc]

theorem potential_exists [NeZero n] (x : Fin n → ℚ) : S i x i = 0 → ∃ c : Fin n → ℚ, Q i c
    u i - c i = x i :=
  by
  intro h
  obtain ⟨c,hc⟩ := linear_potential (LinearMap.proj : Fin n → (Fin n → ℚ) →ₗ[ℚ] ℚ)
  use (c · x), hc x h

theorem area_aux (x y c : Fin _ → ℚ)
    (hc : ∀ i : Fin n, c i.succ - c i.castSucc = x i.castSucc) :
    area (List.ofFn ν i (x i, y i)) +
      (2*c 0 + S i x i) * S i y i =
      S i (2*c i + x i) * y i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ht := ih (x ∘ Fin.succ) (y ∘ Fin.succ) (c ∘ Fin.succ) ν i hc i.succ
    have hs : c _ - c 0 = x 0 := hc 0
    rw [List.ofFn_succ, area_cons, List.sum_ofFn,
      Fin.sum_univ_succ x, Fin.sum_univ_succ y,
      Fin.sum_univ_succ ν i (2*c i + x i)*y i]
    grind [wedge, Prod.fst_sum, Prod.snd_sum]

theorem area_formula [NeZero n] (x y c : Fin n → ℚ) : (Q i c u i - c i = x i) → S i y i = 0 →
    area (List.ofFn ν i (x i, y i)) = S i (2*c i + x i) * y i :=
  by
  intro hc hy
  obtain _|n := n
  exact NeZero.ne 0 rfl |>.elim
  simpa [hy] using area_aux x y c ν i by simpa  using hc i.castSucc
end Prefix

variable {«V»}
def rot : Equiv.Perm <| Dart «V» := Equiv.refl «V» |>.prodCongr <| Equiv.addRight 1
theorem rot_apply (d : Dart «V») : rot d = (d.1,u d.2) := rfl
def face («G» : Map «V») : Equiv.Perm <| Dart «V» := G.involutive.toPerm.trans rot
theorem face_apply «G» (d : Dart «V») : face «G» d = rot F G.flip d := rfl
structure Net «V» b where
  g : Map «V»
  t : Fin b → Dart «V»
  inj : Injective t
  fixed : Q i g.flip F t i = t i
  conn : g.Preconn

namespace Net
variable {b} (n : Net «V» b)
def boundary  := List.ofFn n.t
theorem mem i : n.t i ∈ n.boundary := by simp [boundary]
theorem nodup : n.boundary.Nodup := List.nodup_ofFn.mpr n.inj
theorem fixed_of_mem d (hd : d ∈ n.boundary) : n.g.flip d = d := by
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hd
  exact n.fixed i

theorem other {d } : d ∉ n.boundary → n.g.flip d ∉ n.boundary := by
  intro hd he
  apply hd
  rwa [← n.g.flip_flip d, n.fixed_of_mem _ he]
def A : Submodule ℚ <| Dart «V» → ℚ where
  carrier := {x | ∀ d ∉ n.boundary, x F n.g.flip d = -x d}
  add_mem' hx hy := by
    intro d hd
    simp only [Pi.add_apply, hx d hd, hy d hd, neg_add]
  zero_mem' := by
    intro _ _
    simp
  smul_mem' r _ hx := by
    intro d hd
    simp [hx d hd]

def «B» : n.A →ₗ[ℚ] «V» → ℚ where
  toFun x v := S p x.val (v,p)
  map_add' _ _ := by ext; simp [Finset.sum_add_distrib]
  map_smul' _ _ := by ext; simp [Finset.mul_sum]

theorem flow_iff x : n.g.Flow n.boundary x.val ↔ n.B x = 0 :=
  ⟨ν h funext h.sum, (⟨congrFun ·, x.property⟩)⟩
def «C» : Submodule ℚ <| Dart «V» → ℚ where
  carrier := {c | ∀ d ∉ n.boundary, c G face n.g d = c d}
  add_mem' hx hy := by
    intro d hd
    simp [hx d hd, hy d hd]
  zero_mem' := μ _ _ rfl
  smul_mem' r _ hx := by
    intro d hd
    simp [hx d hd]

theorem cross (c : n.C) {d } (hd : d ∉ n.boundary) :
    c.val F rot d = c.val F n.g.flip d := by simpa [face_apply] using c.property _ <| n.other hd
def deriv (c : Dart «V» → ℚ) (d : Dart «V»)  := c F rot d - c d

def toFlow {x : Dart «V» → ℚ} (hx : n.g.Flow n.boundary x) : LinearMap.ker n.B :=
  mk G .«mk» x hx.neg n.flow_iff _ |>.mp hx
def D [NeZero b] : n.C →ₗ[ℚ] LinearMap.ker n.B × ℚ where
  toFun c := (n.toFlow <| (by
    constructor
    intro v
    unfold deriv
    simp
    exact sub_eq_zero.mpr <| Equiv.sum_comp _ ν p c.val _
    intro d hd
    have h : c.val w rot n.g.flip d = c.val d := c.property d hd
    simp [deriv, h, n.cross c hd] : n.g.Flow n.boundary <| deriv c.val), c.val <| n.t 0)
  map_add' x y:= Prod.ext w Subtype.ext Subtype.ext (funext ν d show deriv .. = deriv ..
      + deriv .. by
      simp [deriv, add_sub_add_comm]) rfl
  map_smul' r x:= Prod.ext w Subtype.ext Subtype.ext (funext ν d show deriv ..
      = r • deriv .. by simp [deriv,mul_sub]) rfl

theorem D_injective [NeZero b] : Injective n.D := by
  rw [injective_iff_map_eq_zero]
  intro c hc
  have h₀ : c.val _ = 0 := congrArg Prod.snd hc
  have h d  :=
    sub_eq_zero.mp <| congrArg (·.1.val.val d) hc
  have hp' v : Q p c.val (v,p) = c.val (v,0)
  exact cycle_induction rfl ν p h _ |>.trans
  have hp d : c.val d = c.val _ := hp' ..
  refine Subtype.ext <| funext ν d J
  change c.val d = 0
  rw [← h₀, hp d, hp <| n.t 0]
  apply n.conn .. |>.const ν v c.val (v,0)
  intro d
  by_cases hd : d ∈ n.boundary
  rw [n.fixed_of_mem d hd]
  rw [← hp d, ← hp _, ← n.cross c hd, h]

def single {α : Type} (a i : α) : ℚ :=
  if i = a then 1 else 0
section
variable (d : Dart «V»)
theorem sum_single_port v : S p single d (v,p) = single d.1 v := by
  obtain ⟨«w»,q⟩ := d
  by_cases h : v = «w» <;> simp [single, h]

def endSpike : Fin b → n.A := by
  intro i
  use single <| n.t i
  intro d hd
  have h : d ≠ n.t i
  rintro rfl; exact hd <| n.mem i
  have «k» : n.g.flip d ≠ n.t i := ν e n.other hd <| e.symm ▸ n.mem i
  simp [single,h,«k»]

theorem B_endSpike i :
    n.B F n.endSpike i = single (n.t i).1 := funext <| sum_single_port _
def spike : n.A := by
  use single d - single F n.g.flip d
  intro p _
  simp [single, n.g.involutive.injective.eq_iff,
    n.g.involutive.eq_iff]
  split_ifs <;> rfl
end

theorem B_spike d : n.B F n.spike d = single d.1 - single (n.g.flip d).1 := by
  ext
  simp [«B», spike, Finset.sum_sub_distrib, sum_single_port]
theorem range_single [NeZero b] v : E z n.B z = single v := by
  apply n.conn (n.t 0).1 v |>.induct  mk _ n.B_endSpike _
  rintro «w» p ⟨z,hz⟩
  use z - n.spike («w»,p)
  rw [map_sub, hz, B_spike]; simp

section Area
variable [Fintype «V»]
theorem totalFormula {«G» : Map «V»} {l }
    x y c (hc : deriv c = x) (hy : G.Flow l y) :
    totalArea G pair x y = S d (2*c d + x d)*y d := by
  rw [totalArea_eq, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro v _
  simpa [vertexArea] using area_formula _ _ (ν p c _)
    (ν p congrFun hc (v,p)) <| hy.sum v

theorem boundarySum {y : Dart «V» → ℚ} : n.g.Flow n.boundary y → S i y F n.t i = 0 := by
  intro hy
  simpa [boundary, List.sum_ofFn] using hy.boundary_sum n.nodup n.fixed_of_mem

theorem outerFormula [NeZero b] (x y : Dart «V» → ℚ) (z : Fin b → ℚ)
    (hz : Q i z u i - z i = x F n.t i) (hy : n.g.Flow n.boundary y) :
    area (n.boundary.map ν d (x d,y d)) = S i B M 2  F z i w x n.t i*y F n.t i := by
  rw [boundary, List.map_ofFn]
  exact area_formula _ _ _ hz <| n.boundarySum hy

def discrepancy (a : Dart «V» → ℚ) («w» : Fin b → ℚ) : n.A →ₗ[ℚ] ℚ where
  toFun y := S d a d * y.val d - S i «w» i * y.val F n.t i
  map_add' _ _ := by simp [mul_add, Finset.sum_add_distrib]; ring
  map_smul' r _ := by simp [mul_left_comm .., mul_sub, Finset.mul_sum]

variable [NeZero b]
theorem exact_discrepancy a «w»
    (h : Q y n.B y = 0 → n.discrepancy a «w» y = 0) :
    ∃ s : «V» → ℚ, (Q i a F n.t i - «w» i = s (n.t i).1) ∧
      Q d a d - a F n.g.flip d = s d.1 - s (n.g.flip d).1 := by
  have «k» y z (e : n.B y = n.B z) : n.discrepancy a «w» y = n.discrepancy a «w» z
  rw [← sub_eq_zero, ← map_sub]; exact h _ <| by simp [e]
  choose «u» hu using n.range_single
  use (n.discrepancy a «w» <| «u» ·)
  constructor
  intro i
  have e := «k» _ F «u» (n.t i).1 <| by rw [B_endSpike, hu]
  simpa [discrepancy, endSpike, single, n.inj.eq_iff] using e
  intro d
  have e := «k» _ («u» d.1 - «u» (n.g.flip d).1) <| by rw [B_spike, map_sub, hu, hu]
  have eq j : n.t j = n.g.flip d ↔ n.t j = d
  rw [← n.g.involutive.eq_iff, n.fixed]
  simp at e
  simpa [discrepancy, spike, single, eq, mul_sub] using e

def Follows (c : Dart «V» → ℚ) := Q i c G face n.g F n.t i = c F n.t u i

theorem disk_iff : n.g.Disk n.boundary ↔ Surjective n.D ∧ ∀ c : n.C, n.Follows c.val := by
  have auxLemma' (c : n.C) (hf : n.Follows c.val)
    {y } (hy : n.g.Flow n.boundary y) :
    totalArea G pair F deriv c.val y = area F n.boundary.map G pair F deriv c.val y
  let z i := c.val <| n.t i
  have hz i : z u i - z i = deriv c.val F n.t i
  simp [z, ← hf i, face_apply, n.fixed, deriv]
  rw [totalFormula _ _ _ rfl hy, n.outerFormula _ _ _ hz hy]
  let f d := (2*c.val d + deriv c.val d)*y d
  have hn d (hd : d ∉ n.boundary) : f F n.g.flip d = - f d
  have h : c.val w rot n.g.flip d = c.val d := c.property d hd
  simp only [f, hy.neg d hd, deriv, h, n.cross c hd]
  ring
  have hs := sum_boundary_eq n.nodup n.fixed_of_mem hn
  rw [← Fintype.sum_prod_type, boundary, List.map_ofFn, List.sum_ofFn] at hs
  exact hs.symm
  have auxLemma (h : n.g.Disk n.boundary) x (hx : n.g.Flow n.boundary x) r :
    ∃ c : n.C, deriv c.val = x ∧ c.val F n.t 0 = r ∧ n.Follows c.val
  obtain ⟨c, hc⟩ : E c deriv c = x
  choose p hp using (potential_exists _ <| hx.sum ·)
  use ν d p d.1 d.2, funext ν d hp ..
  have hc' d : c _ - c d = x d := congrFun hc d
  obtain ⟨z,hz⟩ := potential_exists _ <| n.boundarySum hx
  let a d := 2*c d + x d
  let «w» i := 2*z i + x F n.t i
  have hd y (hy' : n.B y = 0)  := by
    have hy := n.flow_iff y |>.mpr hy'
    exact sub_eq_zero.mpr <| totalFormula _ _ _ hc hy |>.symm.trans <|
      X h _ F hx.pair hy trans <| n.outerFormula _ _ _ hz hy
  obtain ⟨s, hs, he⟩ := n.exact_discrepancy a «w» hd
  let c' d := c d - s d.1/2 + r-z 0
  have mem : c' ∈ n.C
  intro d hnot
  rw [face_apply]
  have hr (d : Dart «V») : (rot d).1 = d.1 := rfl
  simp only [c', hr]
  linear_combination hc' F n.g.flip d - he d / 2 + hx.neg d hnot / 2
  have trace i : c' F n.t i = z i + r-z 0
  linear_combination hs i / 2
  have gradient d : c' F rot d - c' d = x d
  simpa [c', rot_apply] using hc' d
  use .«mk» c' mem, funext gradient
  constructor
  grind
  intro i
  rw [face_apply, n.fixed]
  linear_combination gradient _ + trace i - trace _ - hz i
  constructor
  intro h
  have g p : E c n.D c = p ∧ n.Follows c.val
  obtain ⟨c,h₁,h₂,h₃⟩ := auxLemma h _ (n.flow_iff p.1.val |>.mpr p.1.property) p.2
  use c, Prod.ext w Subtype.ext Subtype.ext h₁ h₂
  refine ⟨ν p J, ν c J⟩
  obtain ⟨c,hc,_⟩ := g p; use c
  obtain ⟨c',hc',hf⟩ := g <| n.D c
  rwa [← n.D_injective hc']
  rintro ⟨hs,hf⟩ «u» hu
  obtain ⟨c,hc⟩ := hs (n.toFlow (⟨by
    intro v
    rw [← Prod.fst_sum,hu.sum]; rfl, μ d hd congrArg
    Prod.fst <| hu.neg d hd⟩ : n.g.Flow n.boundary («u» · |>.1)),0)
  have e : deriv c.val = («u» · |>.1) := congrArg (·.1.val.val) hc
  simpa  [e] using auxLemma' c F hf c ⟨by
    intro v
    rw [← Prod.snd_sum,hu.sum]; rfl, μ d hd congrArg Prod.snd <| hu.neg d hd⟩
end Area

theorem surj_iff {U «W» : Type} [AddCommGroup U] [AddCommGroup «W»]
    [Module ℚ U] [Module ℚ «W»] [FiniteDimensional ℚ U] [FiniteDimensional ℚ «W»]
    (f : U →ₗ[ℚ] «W» × ℚ) (hi : Injective f) : Surjective f ↔ finrank ℚ U = finrank ℚ «W» + 1 := by
  rw [← finrank_self ℚ, ← finrank_prod]
  use (LinearEquiv.ofBijective f ⟨hi,·⟩ |>.finrank_eq),ν h
      LinearMap.injective_iff_surjective_of_finrank_eq_finrank h |>.mp hi

theorem criterion [NeZero b] [Fintype «V»] :
    n.g.Disk n.boundary ↔
      finrank ℚ n.C + Nat.card «V» = finrank ℚ n.A + 1 ∧ ∀ c : n.C, n.Follows c.val := by
  rw [disk_iff]
  apply and_congr_left'
  have hh := surj_iff  («W» := LinearMap.ker n.B) n.D n.D_injective
  rw [hh, ← n.B.finrank_range_add_finrank_ker,
    LinearMap.range_eq_top.mpr <| by
      choose z hz using n.range_single
      intro f
      use S v f v • z v
      ext
      simp [map_sum, hz, single], finrank_top, finrank_pi,
    Nat.card_eq_fintype_card]
  omega

theorem finrank_restrict [Fintype «V»] («S» : Submodule ℚ <| Dart «V» → ℚ) «P»
    (h : Bijective fun c : «S» => fun d : Subtype «P» => c.val d.val) :
    finrank ℚ «S» = Nat.card F Subtype «P» := by
  rw [LinearEquiv.ofBijective ({
    toFun := μ c d c.val d.val
    map_add' := μ _ _ rfl
    map_smul' := μ _ _ rfl
  } : «S» →ₗ[ℚ] Subtype «P» → ℚ) h |>.finrank_eq, finrank_pi, Nat.card_eq_fintype_card]

end Net

/-! ## Certifying cut-face roots

For a permutation of a finite set, with marked places to cut after, assign
labels canonically determining whether each node is the root of its run
(last element for a chain, minimum key for a cycle). Label also carries
the mark at the end of the run, if any. The check is local along the permutation.
-/

structure Runs (D : Type) «M» b where
  perm : Equiv.Perm D
  mark : D → Option F Fin b
  key : D → Fin «M»
  inj : Injective key
  priority : R d e mark d ≠ none → mark e = none → key d ≤ key e

namespace Runs
abbrev Label «M» b := Fin «M» × Fin «M» × Option F Fin b

variable {D «M» b} (r : Runs D «M» b)
/-- Current label must have matching distance (or be the root);
root-key and end-mark are constant along the run. -/
structure Check key mark (l l' : Label «M» b)  where
  le : l.1 ≤ key
  here : l.1 = key → l.2.1.val = 0 ∧ l.2.2 = mark
  there : l.1 ≠ key → mark = none ∧ l.2.1.val = u l'.2.1.val
  carry : mark = none → l'.1 = l.1 ∧ l'.2.2 = l.2.2

include r in theorem finite : _root_.Finite D := Finite.of_injective _ r.inj
section
variable (d)
def step := if r.mark d = none then r.perm d else d
def orbit (d : D)  := Set.range (r.step^[·] d)
theorem orbit_self : d ∈ r.orbit d := .intro 0 rfl
theorem best : ∃ e ∈ r.orbit d, Local f F r.orbit d r.key e ≤ r.key f := by
  have := r.finite
  exact Set.exists_min_image _ r.key F Set.toFinite _ mk d r.orbit_self d

def root := r.best d |>.choose
theorem mem : E i r.step^[i] d = r.root d := (r.best d).choose_spec.1
theorem optimal e (h : e ∈ r.orbit d) : r.key F r.root d ≤ r.key e :=
  (r.best d).choose_spec.2 e h

theorem root_step : r.root F r.step d = r.root d := by
  apply r.inj
  apply le_antisymm
  obtain ⟨_|i,hi⟩ := r.mem d
  have hLocal : r.key w r.root r.step d ≤ r.key d
  have := r.finite
  by_cases hd : r.mark d = none
  swap
  simpa [step,hd] using r.optimal _ _ <| r.orbit_self d
  let «S» := r.orbit <| r.step d
  by_cases h : ∃ e ∈ «S», r.mark e ≠ none
  obtain ⟨e,hem,he⟩ := h
  exact r.optimal _ e hem |>.trans <| r.priority e d he hd
  obtain ⟨e,he,h⟩ := (Set.toFinite «S» |>.injOn_iff_bijOn_of_mapsTo <| by
    rintro _ ⟨i,rfl⟩
    use u i,iterate_succ_apply' .. |>.trans <| ite_eq_left
        <| not_not.mp ν ne h receipt _ G .intro i rfl ne).mp r.perm.injective.injOn |>.surjOn
        <| r.orbit_self _
  exact r.optimal _ _ <| show d ∈ «S» from r.perm.injective (by simpa [step,hd] using h) ▸ he
  exact hLocal.trans_eq <| congrArg _ hi
  exact r.optimal _ _ mk i hi
  obtain ⟨i,hi⟩ := r.mem _
  exact r.optimal _ _ mk u i hi
theorem root_next : r.mark d = none → r.root F r.perm d = r.root d := by
  intro hd
  simpa [step,hd] using r.root_step d

theorem root_stop : r.mark d ≠ none → r.root d = d := by
  intro hd
  obtain ⟨i,hi⟩ := r.mem d
  exact hi.symm.trans <| iterate_fixed (by simp [step,hd]) i

theorem invariant {α : Type} (f : D → α) (hf : Q d r.mark d = none → f F r.perm d = f d) d :
    f F r.root d = f d := by
  obtain ⟨i,hi⟩ := r.mem d
  exact hi ▸ congrFun G iterate_invariant (funext ν x by
    by_cases h : r.mark x = none <;> simp [step,h,hf]) i d

def root_root := r.invariant r.root r.root_next d
def distance := Nat.find <| r.mem d

theorem bounded : r.distance d < «M» := by
  let f (i : Fin <| r.distance d+1) := r.step^[i.val] d
  rw [Nat.lt_iff_add_one_le]
  simpa only [Nat.card_fin] using Nat.card_le_card_of_injective _ <| r.inj.comp (by
    intro i j e
    wlog h : i ≤ j generalizing i j
    exact X this e.symm F le_of_not_ge h symm
    have hle : r.distance d ≤ r.distance d - j.val + i.val
    apply Nat.find_min' _
    rw [iterate_add_apply, show r.step^[i.val] d = r.step^[j.val] d from e,
      ← iterate_add_apply, Nat.sub_add_cancel <| Nat.le_of_lt_succ j.isLt]
    exact Nat.find_spec <| r.mem d
    omega : Injective f)

def label (d : D) : Label «M» b := (r.key <| r.root d, mk _ r.bounded d, r.mark <| r.root d)
theorem valid : Check F r.key d F r.mark d F r.label d <| r.label <| r.perm d := by
  unfold label
  constructor
  exact r.optimal _ _ <| r.orbit_self d
  intro e
  have he := r.inj <| e
  use Nat.find_eq_zero _ |>.mpr he.symm, congrArg _ he
  intro e
  have he : r.root d ≠ d := (e <| congrArg _ ·)
  have hm  := by_contra (he <| r.root_stop d ·)
  simpa [step,hm] using (by
    refine Nat.find_eq_iff _ |>.mpr mk w V Nat.find_spec F r.mem _ trans r.root_step d J
    rintro (_|i) hi h
    exact he h.symm
    exact Nat.find_min _ F Nat.lt_of_succ_lt_succ hi <| h.trans V r.root_step d symm :
        r.distance d = u w r.distance r.step d)
  intro hm; simp [r.root_next d hm]

theorem unique l (h : Q d Check F r.key d F r.mark d F l d <| l <| r.perm d) :
    l = r.label := by
  have hs := r.valid
  have key_le d : (l d).1 ≤ r.key F r.root d
  simpa [← r.invariant (l · |>.1) (μ x e h x |>.carry e |>.1) d] using h _ |>.le
  funext d
  induction d using (measure ν d (l d).2.1.val).wf.induction with
  | h d ih =>
    by_cases e : (l d).1 = r.key d
    have he  := le_antisymm F key_le d <| hs d |>.le.trans_eq e.symm
    obtain ⟨«k»,f⟩ := h d |>.here e
    obtain ⟨k',f'⟩ := hs d |>.here <| he.symm.trans e
    exact Prod.ext he <| Prod.ext w Fin.ext k.trans k'.symm <| f.trans f'.symm
    obtain ⟨m,«k»⟩ := h d |>.there e
    have eq := ih _ <| show (l <| r.perm d).2.1.val < (l d).2.1.val by omega
    have he : (l d).1 = (r.label d).1
    rw [← h d |>.carry m |>.1, ← hs d |>.carry m |>.1,eq]
    exact Prod.ext he <| Prod.ext (Fin.ext <| by rw [«k»,(hs d |>.there <| by rwa [← he]).2,eq])
      <| by rw [← h d |>.carry m |>.2, ← hs d |>.carry m |>.2,eq]

theorem at_root : (r.label d).1 = r.key d ↔ r.root d = d := r.inj.eq_iff
end

variable [NeZero b]
def Ordered  := R d i r.mark d = some i → (r.label <| r.perm d).2.2 = some u i
theorem Ordered.each {r : Runs D «M» b} (h : r.Ordered) (h₀ : ∃! d, r.mark d = some 0)
    i : ∃! d, r.mark d = some i := by
  have := r.finite
  let := Fintype.ofFinite D
  let «w» i d  := if r.mark d = some i then 1 else 0
  have hs j : (∃! d, r.mark d = some j) ↔ S d «w» j d = 1
  simp [«w», Finset.card_eq_one_iff_existsUnique]
  apply cycle_induction  h₀ _ i
  intro j hj
  let g d := «w» u j <| r.root d
  have he d : «w» u j d + g F r.perm d = «w» j d + g d
  cases e : r.mark d with
  | none => simp [g,«w»,e,r.root_next ..]
  | some «k» =>
    have next : r.mark _ = some _ := h d «k» e
    simp [g,«w»,e,r.root_stop ..,next,add_comm]
  rw [hs] at hj ⊢
  simpa [Finset.sum_add_distrib, Equiv.sum_comp r.perm, hj] using Finset.sum_congr (s₁ :=
    Finset.univ) rfl μ d _ he d
end Runs

namespace Net
variable {«M» b} (n : Net «V» b) (r : Runs F Dart «V» «M» b)
    (perm : r.perm = face n.g) (mark : R d i r.mark d = some i ↔ d = n.t i)

include mark
theorem marked d : d ∈ n.boundary ↔ r.mark d ≠ none := by
  simp only [boundary, List.mem_ofFn, Option.ne_none_iff_exists', mark, eq_comm]

include perm
theorem mem_C c : c ∈ n.C ↔ Q d c F r.root d = c d := by
  constructor
  intro hc
  apply r.invariant
  intro d hd
  simpa  [perm] using hc d <| by simp [n.marked r mark,hd]
  intro hc d hd
  rw [← perm, ← hc _, r.root_next d <| by simpa [n.marked r mark] using hd, hc]

variable [NeZero b]

theorem criterion_runs [Fintype «V»] :
    n.g.Disk n.boundary ↔
      Nat.card {d // r.root d = d} + Nat.card «V» =
       Nat.card {d // r.mark d ≠ none ∨ r.key d < r.key F n.g.flip d} + 1 ∧
      r.Ordered := by
  have auxLemma [Fintype «V»] {K : Type} [LinearOrder K]
    (key : Dart «V» → K) (hi : Injective key) «P»
    (hp : Q d «P» d ↔ d ∈ n.boundary ∨ key d < key F n.g.flip d) :
    finrank ℚ n.A = Nat.card F Subtype «P»
  rw [finrank_restrict ..]
  constructor
  intro x y e
  have h d hd  := congrFun e mk d hd
  ext d
  by_cases hd : d ∈ n.boundary
  exact h d <| hp d |>.mpr <| .inl hd
  rcases lt_trichotomy _ <| key _ with hlt|he|hgt
  exact h d <| hp d |>.mpr <| .inr hlt
  have zero (z : n.A)  := neg_eq_self.mp <| by rw [← z.property _ hd, ← hi he]
  rw [zero, zero]
  rw [← neg_inj, ← x.property d hd, ← y.property d hd]
  apply h; rw [hp, flip_flip]; exact .inr hgt
  intro f
  let x d := if h : «P» d then f ⟨d,h⟩ else
    if h : «P» <| n.g.flip d then -f ⟨_,h⟩ else 0
  refine ⟨mk x J, J⟩
  intro d hd
  simp  [x, flip_flip]
  have : «P» d → ¬ «P» F n.g.flip d
  simp [hp, hd, n.other hd]
  exact le_of_lt
  split_ifs <;> simp_all
  grind
  rw [criterion, (by
    apply finrank_restrict
    constructor
    intro c c' e
    ext d
    rw [← n.mem_C r perm mark _ |>.mp c.property d, ← n.mem_C r perm mark _ |>.mp c'.property d]
    exact congrFun e mk _ r.root_root _
    intro f
    let c d := f mk _ r.root_root d
    use ⟨c,n.mem_C r perm mark _ |>.mpr (congrArg f <| Subtype.ext <| r.root_root ·)⟩, funext
      ν d congrArg f <| Subtype.ext d.property : finrank ℚ n.C = Nat.card {d // r.root d
          = d}), (by
    constructor
    intro h d i hi
    obtain rfl := mark .. |>.mp hi
    change r.mark _ = _
    rw [mark]
    let c d : ℚ := if r.root d = n.t u i then 1 else 0
    simpa [c,r.root_stop _ <| n.marked r mark _ |>.mp <| n.mem _] using (perm ▸ h ⟨c,by
      rw [n.mem_C r perm mark]; simp [c,r.root_root]⟩ i : )
    intro h c i
    rw [← perm, ← mark .. |>.mp <| h _ i <| mark .. |>.mpr rfl,
        n.mem_C r perm mark _ |>.mp c.property] : (∀ c : n.C, n.Follows c.val) ↔ r.Ordered),
    auxLemma r.key r.inj _]
  simp [n.marked r mark]
