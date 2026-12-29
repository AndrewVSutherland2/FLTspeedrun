module -- Revised for ShortFLT9, adapted from OpenAI.
public import OAI.NumberTheory.Transcendence.Tensor.Diagonal.DiskBasic
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.DiskEuler
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Routing boundary flows and a minor sparsity estimate

For the sparsity estimate see the last two sections.

Every connected port map, irrespective of genus, allows routing arbitrary
zero-sum flows on its exposed stubs in *some* boundary order, achieving the
corresponding area exactly. The routing can be taken linear.

We maximize the orbit of a dart under local switches. Connectivity forces
the resulting tour to visit every dart. Integrating along that tour gives
the routing and its area formula.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map
variable {V : Type} {G : Map V}
theorem list_sum_pair {α : Type} (l : List α) (x y : α → ℚ) :
    (l.map (pair x y)).sum = ((l.map x).sum, (l.map y).sum) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; rfl

structure Routing (G : Map V) (l : List (Dart V)) where
  route : (Dart V → ℚ) →ₗ[ℚ] (Dart V → ℚ)
  agree (x : Dart V → ℚ) (d : Dart V) (hd : d ∈ l) : route x d = x d

  flow (x : Dart V → ℚ) (hb : (l.map x).sum = 0) : G.Flow l (route x)
  area_eq (x y : Dart V → ℚ) (hx : (l.map x).sum = 0) (hy : (l.map y).sum = 0) :
    totalArea (pair (route x) (route y)) = area (l.map (pair x y))

private theorem exists_assign {α : Type} {l : List α} (hl : l.Nodup)
    (u : List Plane) (hu : u.length = l.length) : ∃ f, l.map f = u := by
  classical
  refine ⟨Function.extend l.get (u.get ∘ Fin.cast hu.symm) 0, ?_⟩
  refine List.ext_get (by simp [hu]) fun j h h' => ?_
  rw [List.get_eq_getElem, List.getElem_map]
  exact hl.injective_get.extend_apply _ _ ⟨j,hu ▸ h'⟩

theorem Routing.openLift {l : List (Dart V)} (r : G.Routing l) (hl : l.Nodup) : G.OpenLift l := by
  intro u hu hb
  obtain ⟨f,rfl⟩ := exists_assign hl u hu
  let x d := (f d).1
  let y d := (f d).2
  change (l.map (pair x y)).sum = 0 at hb
  rw [list_sum_pair] at hb
  obtain ⟨hx, hy⟩ := Prod.mk.inj hb
  exact ⟨_, (r.flow x hx).pair (r.flow y hy),
    List.map_congr_left fun d hd => Prod.ext (r.agree x d hd) (r.agree y d hd),
    r.area_eq _ _ hx hy⟩

open Equiv Equiv.Perm Euler
private theorem tour [Fintype V] (conn : G.Preconn) (a : Dart V) :
    ∃ (n : ℕ) (e : Fin (n+1) ≃ Dart V) (σ : Perm (Dart V)),
      (∀ i, e (i+1) = σ (e i)) ∧ ∀ d,
        (σ d = rot d ∧ σ (G.flip d) = rot (G.flip d)) ∨
        (σ d = rot (G.flip d) ∧ σ (G.flip d) = rot d) := by
  classical
  let legal (σ : Perm (Dart V)) := ∀ d, σ d = rot d ∨ σ d = rot (G.flip d)
  let orbit (σ : Perm (Dart V)) := Finset.univ.filter (σ.SameCycle a)
  have mem (σ : Perm (Dart V)) x : x ∈ orbit σ ↔ σ.SameCycle a x := by simp [orbit]
  obtain ⟨σ,hσ,hmax⟩ := (Finset.univ.filter legal).exists_max_image
    (fun σ => (orbit σ).card) ⟨rot, Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun _ => .inl rfl⟩⟩
  replace hσ := (Finset.mem_filter.mp hσ).2
  have choices d : (σ d = rot d ∧ σ (G.flip d) = rot (G.flip d)) ∨
      (σ d = rot (G.flip d) ∧ σ (G.flip d) = rot d) := by
    have hd := hσ d
    have hf := hσ (G.flip d)
    rw [G.flip_flip] at hf
    have := σ.injective.ne (a₁ := d) (a₂ := G.flip d)
    grind
  have closed d (hd : σ.SameCycle a d) : σ.SameCycle a (G.flip d) := by
    by_contra he
    let τ := σ * swap d (G.flip d)
    have good : legal τ := by
      intro x
      by_cases h : x = d
      · subst x; simpa [τ] using (choices d).elim (fun h => Or.inr h.2) (fun h => Or.inl h.2)
      by_cases h' : x = G.flip d
      · subst x; simpa [τ] using (hσ d).symm
      simpa [τ, swap_apply_of_ne_of_ne h h'] using hσ x
    have wide (x) (hx : σ.SameCycle a x) : τ.SameCycle (G.flip d) x := by
      obtain ⟨n,rfl⟩ := (hd.symm.apply_left.trans hx).exists_nat_pow_eq
      clear hx
      have base : τ.SameCycle (G.flip d) (σ d) := by
        simpa [τ] using (SameCycle.refl τ (G.flip d)).apply_right
      induction n with
      | zero => simpa using base
      | succ n ih =>
        rw [pow_succ', mul_apply]
        by_cases h : (σ ^ n) (σ d) = d
        · rwa [h]
        have h' : (σ ^ n) (σ d) ≠ G.flip d := fun e => he (e ▸ by simpa using hd)
        simpa [τ, swap_apply_of_ne_of_ne h h'] using ih.apply_right
    have inc (x) (hx : σ.SameCycle a x) := (wide a (.refl _ _)).symm.trans (wide x hx)
    apply (hmax τ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,good⟩)).not_gt
    exact Finset.card_lt_card ⟨fun x hx => (mem _ _).mpr (inc x ((mem _ _).mp hx)),
      fun h => he ((mem _ _).mp (h ((mem _ _).mpr (wide a (.refl _ _)).symm)))⟩
  have vertex (d) (hd : σ.SameCycle a d) (r : Port) : σ.SameCycle a (d.1,r) := by
    have all := cycle_induction (P := fun i : Port => σ.SameCycle a (d.1,d.2+i))
      (by simpa using hd) (fun i hi => by
        rw [← add_assoc]
        change σ.SameCycle a (rot (d.1,d.2+i))
        rcases choices (d.1,d.2+i) with h|h
        · exact h.1 ▸ hi.apply_right
        · exact h.2 ▸ (closed _ hi).apply_right)
    simpa using all (r - d.2)
  have full (d : Dart V) : σ.SameCycle a d :=
    (conn a.1 d.1).induct (P := fun v => ∀ r, σ.SameCycle a (v,r))
      (vertex a (.refl _ _)) (fun u i hu => vertex _ (closed _ (hu i))) d.2
  have cyc : σ.IsCycleOn (↑(Finset.univ : Finset (Dart V))) :=
    ⟨σ.bijOn (by simp), fun x _ y _ => (full x).symm.trans (full y)⟩
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero
    (Finset.Nonempty.card_pos (Finset.univ_nonempty_iff.mpr ⟨a⟩)).ne'
  rw [Nat.succ_eq_add_one] at hn
  let f (i : Fin (n+1)) := (σ ^ i.val) a
  have surj : Function.Surjective f := by
    intro b
    obtain ⟨m, hm, h⟩ := cyc.exists_pow_eq (Finset.mem_univ a) (Finset.mem_univ b)
    exact ⟨⟨m,hn ▸ hm⟩, h⟩
  refine ⟨n, ofBijective f ((Fintype.bijective_iff_surjective_and_card f).mpr
    ⟨surj, by rw [Fintype.card_fin, ← hn, Finset.card_univ]⟩), σ, ?_, choices⟩
  intro i
  change (σ ^ (i+1).val) a = σ ((σ ^ i.val) a)
  rw [Fin.val_add_one, ← mul_apply, ← pow_succ']
  split
  · subst i; simpa [hn] using (cyc.pow_card_apply (Finset.mem_univ a)).symm
  · rfl

theorem sum_map_ite_filter {α M : Type} [AddMonoid M]
    (p : α → Prop) [DecidablePred p] (l : List α) (f : α → M) :
    (l.map (fun a => if p a then f a else 0)).sum =
      ((l.filter (p ·)).map f).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => by_cases h : p a <;> simp [h, ih]

theorem area_map_ite_filter {α : Type}
    (p : α → Prop) [DecidablePred p] (l : List α) (f : α → Plane) :
    area (l.map (fun a => if p a then f a else 0)) =
      area ((l.filter (p ·)).map f) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, area_cons, ih, sum_map_ite_filter]
    by_cases h : p a <;> simp [h,area_cons]

theorem exists_routing [Finite V] (conn : G.Preconn)
    (p : Dart V → Prop) (fixed : ∀ d, p d → G.flip d = d) :
    ∃ l, l.Nodup ∧ (∀ d, d ∈ l ↔ p d) ∧ Nonempty (G.Routing l) := by
  classical
  let := Fintype.ofFinite V
  rcases isEmpty_or_nonempty V with h|h
  ·
    exact ⟨[], by simp, fun d => isEmptyElim d,
      ⟨0, by simp, fun _ _ => ⟨fun v => isEmptyElim v,fun d => isEmptyElim d⟩,
        by simp [totalArea_eq]⟩⟩
  obtain ⟨n,e,σ,next_eq,choice⟩ := tour conn (Classical.arbitrary V,0)
  let l := (List.ofFn e).filter (p ·)
  have hl : l.Nodup := (List.nodup_ofFn.mpr e.injective).filter _
  have mem d : d ∈ l ↔ p d := by
    simp only [l,List.mem_filter,decide_eq_true_eq,List.mem_ofFn,e.surjective d,true_and]
  let Z (d : Dart V) : (Dart V → ℚ) →ₗ[ℚ] ℚ := if p d then LinearMap.proj d else 0
  have z d x : Z d x = if p d then x d else 0 := by unfold Z; split <;> rfl
  have sumZ x (hx : (l.map x).sum = 0) : ∑ i, Z (e i) x = 0 := by
    simpa only [z,List.map_ofFn,List.sum_ofFn,Function.comp_apply] using
      (sum_map_ite_filter p (List.ofFn e) x).trans hx
  obtain ⟨C,hC⟩ := linear_potential fun i => Z (e i)
  let c (d : Dart V) := C (e.symm d)
  have arc x (hx : (l.map x).sum = 0) (i) : c (e (i+1)) x - c (e i) x = Z (e i) x := by
    simpa only [c, Equiv.symm_apply_apply] using hC x (sumZ x hx) i
  have delta x (hx : (l.map x).sum = 0) d : c (σ d) x - c d x = Z d x := by
    simpa only [next_eq,Equiv.apply_symm_apply] using arc x hx (e.symm d)
  let R : (Dart V → ℚ) →ₗ[ℚ] (Dart V → ℚ) :=
    LinearMap.pi fun d => if p d then LinearMap.proj d else c (rot d) - c d
  have agree x d (hd : p d) : R x d = x d := by simp [R,hd]
  have grad x (hx : (l.map x).sum = 0) d : c (rot d) x - c d x = R x d := by
    by_cases hd : p d
    · have hσ : σ d = rot d := by simpa [fixed d hd] using (choice d).imp And.left And.left
      simpa [hσ, z, hd, agree x d hd] using delta x hx d
    · simp [R,hd]
  have edge d (hd : d ∉ l) :
      (∀ x, (l.map x).sum = 0 → R x d = 0 ∧ R x (G.flip d) = 0) ∨
      (∀ x, (l.map x).sum = 0 → R x d = c (G.flip d) x - c d x ∧
        R x (G.flip d) = c d x - c (G.flip d) x) := by
    have h := mt (mem d).mpr hd
    have h' : ¬p (G.flip d) := fun ht => h (by rwa [← G.flip_flip d, fixed _ ht])
    rcases choice d with hσ|hσ
    · left; intro x hx
      simpa only [hσ.1,hσ.2,grad x hx,z,ite_eq_right h,ite_eq_right h'] using
        And.intro (delta x hx d) (delta x hx (G.flip d))
    · right; intro x hx
      grind
  have flow x (hx : (l.map x).sum = 0) : G.Flow l (R x) := by
    constructor
    · intro v
      simp only [← grad x hx, Finset.sum_sub_distrib]
      exact sub_eq_zero.mpr (Equiv.sum_comp (Equiv.addRight 1) fun p => c (v,p) x)
    · intro d hd
      rcases edge d hd with h|h <;> simp [(h x hx).1,(h x hx).2]
  refine ⟨l,hl,mem,⟨R,fun x d hd => agree x d ((mem d).mp hd),flow,?_⟩⟩
  intro x y hx hy
  let g d := (2*c d x + R x d)*R y d
  have neg d (hd : d ∉ l) : g (G.flip d) = -g d := by
    rcases edge d hd with h|h <;>
      simp only [g,(h x hx).1,(h x hx).2,(h y hy).1,(h y hy).2] <;> ring
  rw [Net.totalFormula _ _ (fun d => c d x) (funext (grad x hx)) (flow y hy), Fintype.sum_prod_type]
  refine (sum_boundary_eq hl (fun d hd => fixed d ((mem d).mp hd)) neg).symm.trans ?_
  have xy : (fun d => if p d then pair x y d else 0) = fun d => (Z d x, Z d y) := by
    funext d; rw [z,z]; split <;> rfl
  rw [← sum_map_ite_filter p, ← area_map_ite_filter p, xy, List.map_ofFn, List.map_ofFn,
      List.sum_ofFn]
  refine Eq.trans ?_ (area_formula (fun i => Z (e i) x) _ (fun i => c (e i) x)
        (arc x hx) (sumZ y hy)).symm
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : p (e i)
  · simp [g, z, h, agree x _ h, agree y _ h]
  · simp [z,h]
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
theorem HasOpenLift.assemblyStep : HasOpenLift where
  order G h S fixed := by
    obtain ⟨l,hl,mem,⟨r⟩⟩ := Map.exists_routing h S fixed
    refine ⟨l.length, l.get, hl.injective_get, ?_, ?_⟩
    · simp [mem]
    · simpa only [List.ofFn_get] using r.openLift hl
end OAI.NumberTheory.Transcendence.Tensor.Diagonal

/-! ## Contraction lemma

For the sparse-minor bound we need a linear version of patch replacement,
where each patch is collapsed to a single high-valence vertex. A low rank
bound (`Limited`) passes to the contracted graph with an appropriate choice
of cyclic words. -/

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Minor
variable {V I : Type}
def Skew (x : I → I → ℚ) : Prop := ∀ i j, x j i = -(x i j)
def Balanced (l : I → List I) (x : I → I → ℚ) : Prop := ∀ i, ((l i).map (x i)).sum = 0
def LowRank [Fintype I] (l : I → List I) (k : ℕ) : Prop :=
  ∃ r : (I → I → ℚ) →ₗ[ℚ] (Fin k → ℚ), ∀ (x y : I → I → ℚ),
    Skew x → Skew y → Balanced l x → Balanced l y → r x = 0 →
    ∑ i, area ((l i).map (pair (x i) (y i))) = 0

private theorem representatives [Fintype I] (G : Map V) (p : V → I) (s : Finset I) :
    ∃ use : Dart V → Prop,
      (∀ d, use d → (p d.1, p (G.flip d).1) ∈ G.arcs p s) ∧
      (∀ d, use d → use (G.flip d)) ∧
      (∀ i j, (i, j) ∈ G.arcs p s →
        ∃! d, use d ∧ p d.1 = i ∧ p (G.flip d).1 = j) := by
  classical
  -- Choose one dart in the increasing direction of each edge, then include its reverse.
  let e := Fintype.equivFin I
  choose f src tgt using fun i j (h : (i,j) ∈ G.arcs p s) => ((mem_arcs ..).mp h).2.2.2
  have rev i j (h : (i,j) ∈ G.arcs p s) : (j,i) ∈ G.arcs p s := by
    obtain ⟨hi,hj,ne,_⟩ := (mem_arcs ..).mp h
    exact (mem_arcs ..).mpr ⟨hj,hi,ne.symm,G.flip (f _ _ h),tgt _ _ h,by simp [src]⟩
  refine ⟨fun d => ∃ i j h, e i < e j ∧ (d = f i j h ∨ d = G.flip (f i j h)), ?_, ?_, ?_⟩
  · rintro d ⟨i,j,h,_,rfl|rfl⟩ <;> simp only [flip_flip, src, tgt]
    · exact h
    · exact rev _ _ h
  · rintro d ⟨i,j,h,lt,rfl|rfl⟩ <;> exact ⟨i,j,h,lt,by simp⟩
  · intro i j hij
    rcases lt_or_gt_of_ne (e.injective.ne ((mem_arcs ..).mp hij).2.2.1) with h|h
    · refine ⟨_, ⟨⟨i,j,hij,h,.inl rfl⟩,src _ _ hij,tgt _ _ hij⟩, ?_⟩
      rintro d ⟨⟨k,l,t,o,rfl|rfl⟩,u,v⟩ <;> grind [flip_flip]
    · have hji := rev _ _ hij
      refine ⟨_, ⟨⟨j,i,hji,h,.inr rfl⟩,tgt _ _ hji,by simp [src]⟩, ?_⟩
      rintro d ⟨⟨k,l,t,o,rfl|rfl⟩,u,v⟩ <;> grind [flip_flip]

theorem contraction [Finite V] [Fintype I] {G : Map V} {k : ℕ} (hg : G.Limited k)
    (p : V → I) (hp : G.Part p) (s : Finset I) :
    ∃ l : I → List I, (∀ i, (l i).Nodup) ∧
      (∀ i j, j ∈ l i ↔ (i,j) ∈ G.arcs p s) ∧ LowRank l k := by
  classical
  let := Fintype.ofFinite V
  obtain ⟨use,hu,hflip,he⟩ := representatives G p s
  let W i := {v // p v = i}
  let H i : Map (W i) := G.induce (p · = i)
  let emb (i) : Dart (W i) → Dart V := onDart Subtype.val
  let tgt (i) (d : Dart (W i)) := p (G.flip (emb i d)).1
  have src (i) (d) : p (emb i d).1 = i := d.1.property
  have arc (i d) (hd : use (emb i d)) : (i, tgt i d) ∈ G.arcs p s := by
    grind
  have ne (i d) (hd : use (emb i d)) : tgt i d ≠ i :=
    ((mem_arcs ..).mp (arc _ _ hd)).2.2.1.symm
  have fixed (i d) (nd : tgt i d ≠ i) : (H i).flip d = d :=
    G.induce_flip_of_neg _ _ nd
  choose b nod mem routing using fun i =>
    exists_routing (hp i) (fun d => use (emb i d)) (fun d hd => fixed i d (ne i d hd))

  let l i := (b i).map (tgt i)
  refine ⟨l, ?_, ?_, ?_⟩
  · intro i
    refine (nod i).map_on fun d hd e he' eq => ?_
    have de := (mem i d).mp hd
    have same := (he _ _ (arc i d de)).unique
      (show use (emb i d) ∧ _ from ⟨de,src i d,rfl⟩)
      (show use (emb i e) ∧ _ from ⟨(mem i e).mp he',src i e,eq.symm⟩)
    exact Prod.ext (Subtype.ext (congrArg Prod.fst same)) (congrArg (fun d : Dart V => d.2) same)
  · intro i j
    constructor
    · grind
    · intro h
      obtain ⟨d,⟨hd,eq,eq'⟩,_⟩ := he i j h
      exact List.mem_map.mpr ⟨(⟨d.1,eq⟩, d.2), (mem _ _).mpr hd, eq'⟩
  let r (i) : (H i).Routing (b i) := (routing i).some
  let inpt (i) (x : I → I → ℚ) (d) := x i (tgt i d)
  let piece (i) : (I → I → ℚ) →ₗ[ℚ] Dart (W i) → ℚ := (r i).route.comp
    (⟨⟨inpt i, fun _ _ => rfl⟩, fun _ _ => rfl⟩ : (I → I → ℚ) →ₗ[ℚ] Dart (W i) → ℚ)
  let mk (d : Dart V) : Dart (W (p d.1)) := (⟨_,rfl⟩,d.2)
  let liftX : (I → I → ℚ) →ₗ[ℚ] Dart V → ℚ := LinearMap.pi fun d =>
    (LinearMap.proj (mk d)).comp (piece _)
  have restrict x i d : liftX x (emb i d) = piece i x d := by
    obtain ⟨⟨v,hv⟩,q⟩ := d
    subst i
    rfl
  have bal (x) (hx : Balanced l x) (i) : ((b i).map (inpt i x)).sum = 0 := by
    simpa only [l,List.map_map,Function.comp_def,inpt] using hx i
  have flow (x) (sk : Skew x) (hx : Balanced l x) : G.Flow [] (liftX x) := by
    have localFlow i : (H i).Flow (b i) (piece i x) := (r i).flow _ (bal _ hx _)
    have value d (hd : use d) : liftX x d = x (p d.1) (p (G.flip d).1) :=
      (r _).agree (inpt _ x) (mk d) ((mem _ _).mpr hd)
    have zer d (hd : ¬use d) (cut : p (G.flip d).1 ≠ p d.1) : liftX x d = 0 :=
      (localFlow _).zero (mk d) (mt (mem _ _).mp hd) (fixed _ _ cut)

    constructor
    · exact fun v => (localFlow _).sum ⟨v,rfl⟩
    · intro d _
      by_cases hd : use d
      · simpa only [value _ (hflip d hd), value d hd, flip_flip] using sk _ _
      by_cases cut : p (G.flip d).1 ≠ p d.1
      · have hf : ¬use (G.flip d) := fun h => hd (by simpa using hflip _ h)
        rw [zer _ hf (by simpa using cut.symm), zer _ hd cut, neg_zero]
      have eq : emb _ ((H _).flip (mk d)) = G.flip d := by
        unfold H
        rw [G.induce_flip_of_pos _ _ (not_not.mp cut)]
      rw [← eq, restrict]
      exact (localFlow _).neg (mk d) (mt (mem _ _).mp hd)
  obtain ⟨test,htest⟩ := hg
  refine ⟨test.comp liftX, fun x y sx sy hx hy ker => ?_⟩
  rw [← htest _ ((flow x sx hx).pair (flow y sy hy)) ker, totalArea_eq, ← Fintype.sum_fiberwise p]
  refine Finset.sum_congr rfl fun i _ => ?_
  calc
    _ = totalArea (pair (piece i x) (piece i y)) := by
      rw [show l i = (b i).map (tgt i) from rfl, List.map_map]
      exact ((r i).area_eq _ _ (bal _ hx i) (bal _ hy i)).symm
    _ = totalArea ((pair (liftX x) (liftX y)) ∘ emb i) := by
      congr 1
      funext d
      simp [pair,restrict]
    _ = _ := totalArea_eq _
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Minor

/-! ## Simple minor edge bound

Here we give a direct proof, bypassing Euler's formula.

Take independent uniform colors (red, green, blue) at vertices. In each red
vertex list, group the neighbors two at a time. A green-blue pair is a slot.
Given parameters, one scalar per slot, we send the first flow (x-coordinate)
along red-green edges corresponding to slots, and the second flow along
red-blue edges, using the slot parameter in both cases.

Crucially, total signed area is **positive definite** in the parameters:
at each red vertex each slot contributes a square and different slots don't
interact. At every other vertex one of the flows is absent, so area is zero.

Thus the linear constraints for balancing and testing the flows must be
injective: if they vanish we'd have total area zero. This bounds the number
of slots by 2·(number of relevant vertices) + k, controlling total list
length after averaging over colors.
-/

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Minor
variable {I : Type}
private def slots (c : I → Fin 3) (i : I) : List I → ℕ
  | [] => 0
  | [_] => 0
  | a :: b :: l =>
    slots c i l + if c i = 0 ∧ c a = 1 ∧ c b = 2 then 1 else 0

private theorem slots_vanish (c : I → Fin 3) (i : I) (h : c i ≠ 0) :
    ∀ l, slots c i l = 0
  | [] => rfl
  | [_] => rfl
  | a :: b :: l => by simp [slots, h, slots_vanish c i h l]


section
variable [Fintype I] [DecidableEq I]
open Finset
private theorem colors_count (i a b : I) (ia : i ≠ a) (ib : i ≠ b) (ab : a ≠ b) :
    Fintype.card (I → Fin 3) ≤
      27 * (∑ c : I → Fin 3, if c i = 0 ∧ c a = 1 ∧ c b = 2 then 1 else 0) := by
  let success (c : I → Fin 3) := c i = 0 ∧ c a = 1 ∧ c b = 2
  let force (c : I → Fin 3) (j : I) :=
    if j = i then 0 else if j = a then 1 else if j = b then 2 else c j
  have forced c : success (force c) := by simp [success,force,ia.symm,ib.symm,ab.symm]
  let f (c : I → Fin 3) : (Fin 3 × Fin 3 × Fin 3) × Subtype success :=
    ((c i,c a,c b),⟨force c, forced c⟩)
  have inj : Function.Injective f := by
    intro c d h
    simp [f] at h
    funext j
    have e := congrFun h.2 j
    grind
  simpa [Fintype.card_subtype, success] using Fintype.card_le_of_injective f inj


private theorem slots_many (i : I) : ∀ l : List I, l.Nodup → i ∉ l →
    Fintype.card (I → Fin 3) * l.length ≤
      54 * (∑ c : I → Fin 3, slots c i l) + Fintype.card (I → Fin 3)
  | [], _, _ => by simp
  | [_], _, _ => by simp
  | a :: b :: l, nod, hi => by
    simp only [List.nodup_cons, List.mem_cons, not_or] at nod hi
    have prev := slots_many i l nod.2.2 hi.2.2
    simp only [List.length_cons, slots, sum_add_distrib]
    linarith [colors_count i a b hi.1 hi.2.1 nod.1.1]
end

private structure RowOk (c : I → Fin 3) (l : List I) {n : ℕ}
    (r : (Fin n → ℚ) →ₗ[ℚ] (I → Plane)) : Prop where
  green t j : c j ≠ 1 → (r t j).1 = 0
  blue t j : c j ≠ 2 → (r t j).2 = 0
  outside t j : j ∉ l → r t j = 0
  diagonal t : (l.map (r t)).sum.1 = (l.map (r t)).sum.2
  area_sq t : area (l.map (r t)) = ∑ k, t k ^ 2


private theorem RowOk.skip {c : I → Fin 3} {l : List I} {n : ℕ} {r : (Fin n → ℚ) →ₗ[ℚ] (I → Plane)}
    (h : RowOk c l r) (a : I) (ha : a ∉ l) : RowOk c (a::l) r where
  green := h.green
  blue := h.blue
  outside t j hj := h.outside t j (fun h' => hj (.tail a h'))
  diagonal t := by simpa [h.outside t a ha] using h.diagonal t
  area_sq t := by simpa [h.outside t a ha] using h.area_sq t

private theorem row_push {c : I → Fin 3} {l : List I} {n : ℕ} {r : (Fin n → ℚ) →ₗ[ℚ] (I → Plane)}
    (h : RowOk c l r) (a b : I) (ha : a ∉ l) (hb : b ∉ l) (g : c a = 1) (bl : c b = 2) :
    ∃ r' : (Fin (n+1) → ℚ) →ₗ[ℚ] (I → Plane), RowOk c (a::b::l) r' := by
  classical
  have ab : a ≠ b := by rintro rfl; simp [g] at bl
  let tail : (Fin (n+1) → ℚ) →ₗ[ℚ] (Fin n → ℚ) :=
    ⟨⟨fun t k => t k.succ, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  let h₀ : (Fin (n+1) → ℚ) →ₗ[ℚ] ℚ := LinearMap.proj 0
  let r' : (Fin (n+1) → ℚ) →ₗ[ℚ] (I → Plane) := LinearMap.pi fun j =>
    if j = a then h₀.prod 0 else if j = b then (0 : _ →ₗ[ℚ] ℚ).prod h₀
      else (LinearMap.proj j).comp (r.comp tail)
  have at_j t j : r' t j =
      if j = a then (t 0,0) else if j = b then (0,t 0) else r (tail t) j := by
    simp only [r', LinearMap.pi_apply]
    split_ifs <;> rfl
  have map_eq t : (a::b::l).map (r' t) = (t 0,0) :: (0,t 0) :: l.map (r (tail t)) := by
    have : l.map (r' t) = l.map (r (tail t)) :=
      List.map_congr_left fun j hj => by
        rw [at_j, ite_eq_right (by grind), ite_eq_right (by grind)]
    simp [at_j,ab.symm,this]
  refine ⟨r', ?_, ?_, ?_, ?_, ?_⟩
  · intro t j hj
    grind [h.green]
  · intro t j hj
    grind [h.blue]
  · intro t j hj
    grind [h.outside]
  · simp [map_eq, h.diagonal]

  · intro t
    rw [map_eq, area_cons, area_cons, h.area_sq, Fin.sum_univ_succ]
    have : ∀ j, t (Fin.succ j) = tail t j := fun _ => rfl
    simp [this, wedge, h.diagonal]
    ring

private theorem rows (c : I → Fin 3) (i : I) : ∀ l : List I, l.Nodup →
    ∃ r : (Fin (slots c i l) → ℚ) →ₗ[ℚ] (I → Plane), RowOk c l r
  | [], _ => by rw [slots]; refine ⟨0, ?_, ?_, ?_, ?_, ?_⟩ <;> simp
  | [_], _ => by rw [slots]; refine ⟨0, ?_, ?_, ?_, ?_, ?_⟩ <;> simp
  | a::b::l, nod => by
    obtain ⟨ha,hb,nod⟩ := (List.nodup_cons.mp nod).imp_right List.nodup_cons.mp
    obtain ⟨r,h⟩ := rows c i l nod
    rw [slots]
    by_cases success : c i = 0 ∧ c a = 1 ∧ c b = 2
    · rw [ite_eq_left success]
      exact row_push h _ _ (fun h => ha (.tail _ h)) hb success.2.1 success.2.2
    · rw [ite_eq_right success]
      exact ⟨r,(h.skip b hb).skip a ha⟩

private theorem area_axis {x y : I → ℚ} (l : List I) (h : x = 0 ∨ y = 0) :
    area (l.map (pair x y)) = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, area_cons, ih, list_sum_pair]
    rcases h with rfl|rfl <;> simp [wedge,Pi.zero_def]

private def checks (s : Finset I) (l : I → List I) : (I → I → ℚ) →ₗ[ℚ] (↥s → ℚ) where
  toFun x i := ((l i).map (x i)).sum
  map_add' _ _ := funext fun _ => List.sum_map_add
  map_smul' _ _ := funext fun _ => List.sum_map_mul_left ..

variable [Fintype I]
private theorem slot_bound (s : Finset I) (l : I → List I) (hn : ∀ i, (l i).Nodup)
    (off : ∀ i ∉ s, l i = []) (k : ℕ) (low : LowRank l k) (c : I → Fin 3) :
    ∑ i, slots c i (l i) ≤ s.card + s.card + k := by
  classical
  obtain ⟨test,htest⟩ := low
  choose r hr using fun i => rows c i (l i) (hn i)
  let D := (i : I) → Fin (slots c i (l i)) → ℚ
  let w (i j : I) : D →ₗ[ℚ] Plane := (LinearMap.proj j).comp ((r i).comp (LinearMap.proj i))

  let X : D →ₗ[ℚ] (I → I → ℚ) :=
    LinearMap.pi fun i => LinearMap.pi fun j => (LinearMap.fst ..).comp (w i j - w j i)
  let Y : D →ₗ[ℚ] (I → I → ℚ) :=
    LinearMap.pi fun i => LinearMap.pi fun j => (LinearMap.snd ..).comp (w i j - w j i)
  let check := (((checks s l).comp X).prod ((checks s l).comp Y)).prod (test.comp X)
  suffices inj : Function.Injective check by
    have := LinearMap.finrank_le_finrank_of_injective inj
    rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_pi, Module.finrank_pi] at this
    unfold D at this
    rw [Module.finrank_pi_fintype] at this
    simpa using this
  refine LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr fun t ht => ?_)
  have bal x (h : checks s l x = 0) : Balanced l x := by
    intro i
    by_cases hi : i ∈ s
    · exact congrFun h ⟨i,hi⟩
    · rw [off i hi]; rfl
  have xij i j : X t i j = (r i (t i) j).1 - (r j (t j) i).1 := rfl
  have yij i j : Y t i j = (r i (t i) j).2 - (r j (t j) i).2 := rfl
  change ((checks s l (X t), checks s l (Y t)), test (X t)) = ((0,0),0) at ht
  simp only [Prod.mk.injEq] at ht
  have he := htest (X t) (Y t)
    (fun i j => by simp [xij]) (fun i j => by simp [yij])
    (bal _ ht.1.1) (bal _ ht.1.2) ht.2

  have ar i : area ((l i).map (pair (X t i) (Y t i))) = ∑ j, t i j ^ 2 := by
    by_cases hi : c i = 0
    · have eq : pair (X t i) (Y t i) = r i (t i) := by
        funext j
        simp [pair, xij, yij, (hr j).green _ _ (by simp [hi] : c i ≠ 1),
          (hr j).blue _ _ (by simp [hi] : c i ≠ 2)]
      rw [eq, (hr i).area_sq]
    · have ti : t i = 0 := funext fun j => False.elim (by
        have := j.isLt
        have := slots_vanish c i hi (l i)
        omega)
      rw [area_axis]
      · simp [ti]
      · by_cases g : c i = 1
        · exact .inr (funext fun j => by simp [yij, ti, (hr j).blue _ _ (show c i ≠ 2 by simp [g])])
        · exact .inl (funext fun j => by simp [xij, ti, (hr j).green _ _ g])
  simp_rw [ar] at he
  funext i j
  have hi := (Finset.sum_eq_zero_iff_of_nonneg
    (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))).mp he i (Finset.mem_univ _)
  exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg
    (fun _ _ => sq_nonneg _)).mp hi j (Finset.mem_univ _))

open Finset
theorem length_bound (s : Finset I) (l : I → List I) (hn : ∀ i, (l i).Nodup) (hloop : ∀ i, i ∉ l i)
    (off : ∀ i ∉ s, l i = []) (k : ℕ) (low : LowRank l k) :
    ∑ i, (l i).length ≤ 200*(s.card + k) := by
  classical
  rw [← sum_subset (s.subset_univ) (f := fun i => (l i).length) (fun i _ hi => by simp [off i hi])]
  apply Nat.le_of_mul_le_mul_left _ (Fintype.card_pos (α := I → Fin 3))
  have lo := sum_le_sum (s := s) fun i _ => slots_many i _ (hn i) (hloop i)
  rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_comm, sum_const, smul_eq_mul] at lo
  have hi := sum_le_sum (s := univ) fun c _ =>
    (sum_le_sum_of_subset s.subset_univ).trans (slot_bound s l hn off k low c)
  rw [sum_const, card_univ, smul_eq_mul] at hi
  grind only
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Minor

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
open Finset Map
theorem SparseGenus.assemblyStep : SparseGenus where
  sparse := by
    intro V _ G k hg I _ p hp s
    classical
    let := Fintype.ofFinite I
    obtain ⟨l,nod,mem,low⟩ := Minor.contraction hg p hp s
    have hloop i : i ∉ l i := by simp [mem]
    have off i (hi : i ∉ s) : l i = [] := by simp [List.eq_nil_iff_forall_not_mem, mem, hi]
    apply le_trans _ (Minor.length_bound s l nod hloop off k low)
    apply le_of_eq
    calc
      _ = ∑ x : I × I, if x ∈ G.arcs p s then 1 else 0 := by rw [sum_ite_mem]; simp
      _ = ∑ i : I, (l i).length := by
        rw [Fintype.sum_prod_type]
        refine sum_congr rfl fun i _ => ?_
        rw [sum_boole, show univ.filter (fun j => (i,j) ∈ G.arcs p s) = (l i).toFinset by
            ext j; simpa only [mem_filter, mem_univ, true_and, List.mem_toFinset]
              using (mem i j).symm,
          List.toFinset_card_of_nodup (nod i), Nat.cast_id]
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
