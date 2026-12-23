-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.DiskEuler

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

noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map
variable {«V»} {«G» : Map «V»}
theorem list_sum_pair {α } (l : List α) x y :
    V l.map G pair x y sum = (l.map x |>.sum, l.map y |>.sum) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; rfl

structure Routing («G» : Map «V») (l : List _) where
  route : (Dart «V» → ℚ) →ₗ[ℚ] Dart «V» → ℚ
  agree x d : d ∈ l → route x d = x d

  flow x : V l.map x sum = 0 → G.Flow l F route x
  area_eq x y : V l.map x sum = 0 → V l.map y sum = 0 → totalArea G pair F route x F route y
      = area F l.map G pair x y

theorem Routing.openLift {l } : G.Routing l → l.Nodup → G.OpenLift l := by
  intro r hl «u» hu hb
  obtain ⟨f,rfl⟩ : E f l.map f = «u»
  classical
  use Function.extend l.get (u.get ∘ Fin.cast hu.symm) 0
  apply List.ext_get
  simp [hu]
  intro j h h'
  simp
  exact hl.injective_get.extend_apply ..
  let x d := f d |>.1
  let y d := f d |>.2
  rw [list_sum_pair] at hb
  obtain ⟨hx, hy⟩ := Prod.mk.inj hb
  exact ⟨_, r.flow x hx |>.pair <| r.flow y hy,
    List.map_congr_left μ d hd Prod.ext W r.agree x d hd <| r.agree y d hd,
    r.area_eq _ _ hx hy⟩

open Equiv Equiv.Perm Euler
theorem tour [Fintype «V»] : G.Preconn → Dart «V» → ∃ (n : ℕ) (e : Fin u n ≃ Dart «V») (σ : Perm _),
      (Q i e u i = σ F e i) ∧ Q d σ d = rot d ∧ σ F G.flip d = rot F G.flip d ∨
        σ d = rot F G.flip d ∧ σ F G.flip d = rot d := by
  intro conn a
  classical
  let legal (σ : Perm _) := Q d σ d = rot d ∨ σ d = rot F G.flip d
  let orbit (σ : Perm _) := Finset.univ.filter <| σ.SameCycle a
  have mem σ x : x ∈ orbit σ ↔ σ.SameCycle a x
  simp [orbit]
  obtain ⟨σ,hσ,hmax⟩ := Finset.univ.filter legal |>.exists_max_image
    (orbit · |>.card) mk rot Finset.mem_filter.mpr mk F Finset.mem_univ _ k .inl rfl
  replace hσ := Finset.mem_filter.mp hσ |>.2
  have choices d : σ d = rot d ∧ σ F G.flip d = rot F G.flip d ∨
      σ d = rot F G.flip d ∧ σ F G.flip d = rot d
  have hf := hσ <| G.flip d
  simp at hf
  have := σ.injective.ne (a₁ := d) (a₂ := G.flip d)
  grind
  have closed d (hd : σ.SameCycle a d) : σ.SameCycle a <| G.flip d
  by_contra he
  let τ := σ * swap d F G.flip d
  have wide x (hx : σ.SameCycle a x) : τ.SameCycle F G.flip d x
  obtain ⟨n,rfl⟩ := hd.symm.apply_left.trans hx |>.exists_nat_pow_eq
  clear hx
  have base  := by
    simpa [τ] using X SameCycle.refl τ F G.flip d apply_right
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [pow_succ', mul_apply]
    by_cases h : (σ ^ n) F σ d = d
    rwa [h]
    simpa [τ, swap_apply_of_ne_of_ne h (ν e he <| e ▸ by simpa  : (σ ^ n) _ ≠ G.flip d)] using
      ih.apply_right
  have inc x hx := (wide a <| .refl ..).symm.trans <| wide x hx
  apply (hmax τ <| Finset.mem_filter.mpr mk F Finset.mem_univ _ by
    intro x
    by_cases h : x = d
    subst x; simpa [τ] using choices d |>.elim (ν h Or.inr h.2) ν h Or.inl h.2
    by_cases h' : x = G.flip d
    subst x; simpa [τ] using hσ d |>.symm
    simpa [τ, swap_apply_of_ne_of_ne h h'] using hσ x).not_gt
  exact Finset.card_lt_card ⟨μ x hx mem .. |>.mpr <| inc x <| mem .. |>.mp hx,
    ν h he <| mem .. |>.mp <| h <| mem .. |>.mpr X wide a Res .refl symm⟩
  have vertex d (hd : σ.SameCycle a d) r  := by
    simpa using cycle_induction («P» := fun i : Port => σ.SameCycle a (d.1,d.2+i))
      (by simpa ) (μ i hi by
        rw [← add_assoc]
        change σ.SameCycle a <| rot (d.1,d.2+i)
        rcases choices _ with h|h
        exact h.1 ▸ hi.apply_right
        exact h.2 ▸ X closed _ hi apply_right) <| r - d.2
  have full d : σ.SameCycle a d :=
    conn .. |>.induct («P» := ν v Q r σ.SameCycle ..)
      G vertex a Res .refl (names «u» i hu vertex _ <| closed _ <| hu i) d.2
  have cyc : σ.IsCycleOn ↑ T Finset.univ w Finset Dart «V» :=
    ⟨σ.bijOn <| by simp, fun x _ y _ => full x |>.symm.trans <| full y⟩
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero
    V Finset.Nonempty.card_pos F Finset.univ_nonempty_iff.mpr ⟨a⟩ ne'
  rw [Nat.succ_eq_add_one] at hn
  let f (i : Fin <| u n) := (σ ^ i.val) a
  refine ⟨n, ofBijective f <| Fintype.bijective_iff_surjective_and_card f |>.mpr
    ⟨by
    intro b
    obtain ⟨m, hm, h⟩ := cyc.exists_pow_eq F Finset.mem_univ a <| Finset.mem_univ b
    exact .intro ⟨m,hn ▸ hm⟩ h, by rw [Fintype.card_fin, ← hn, Finset.card_univ]⟩, σ, J, choices⟩
  intro i
  change (σ ^ (u i).val) a = σ F (σ ^ i.val) a
  rw [Fin.val_add_one, ← mul_apply, ← pow_succ']
  split
  subst i; simpa [hn] using V cyc.pow_card_apply F Finset.mem_univ a symm
  rfl

theorem sum_map_ite_filter {α «M» : Type} [AddMonoid «M»]
    p [DecidablePred p] (l : List α) (f : α → «M») :
    (l.map ν a if p a then f a else 0).sum =
      ((l.filter (p ·)).map f).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => by_cases h : p a <;> simp [h, ih]

theorem exists_routing [Finite «V»] (conn : G.Preconn)
    (p : Dart «V» → Prop) (fixed : Q d p d → G.flip d = d) :
    E l l.Nodup ∧ (Q d d ∈ l ↔ p d) ∧ Nonempty F G.Routing l := by
  have auxLemma {α : Type}
    p [DecidablePred p] (l : List α) f :
    area (l.map ν a if p a then f a else 0) =
      area ((l.filter (p ·)).map f)
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, area_cons, ih, sum_map_ite_filter]
    by_cases h : p a <;> simp [h,area_cons]
  classical
  let := Fintype.ofFinite «V»
  rcases isEmpty_or_nonempty «V»
  exact ⟨[], by simp, isEmptyElim,
    0, by simp, μ _ _ mk isEmptyElim isEmptyElim,
      by simp [totalArea_eq]⟩
  obtain ⟨n,e,σ,next_eq,choice⟩ := tour conn (Classical.arbitrary «V»,0)
  let l := List.ofFn e |>.filter (p ·)
  have hl : l.Nodup := List.nodup_ofFn.mpr e.injective |>.filter _
  have mem d : d ∈ l ↔ p d
  simp only [l,List.mem_filter,decide_eq_true_eq,List.mem_ofFn,e.surjective d,true_and]
  let «Z» d : (Dart «V» → ℚ) →ₗ[ℚ] ℚ := if p d then LinearMap.proj d else 0
  have z d x : «Z» d x = if p d then x d else 0
  unfold «Z»; split <;> rfl
  have sumZ x (hx : V l.map x sum = 0) : S i «Z» F e i x = 0
  simpa only [z,List.map_ofFn,List.sum_ofFn,Function.comp_apply] using
    sum_map_ite_filter .. |>.trans hx
  obtain ⟨«C»,hC⟩ := linear_potential ν i «Z» <| e i
  let c d := «C» <| e.symm d
  have arc x (hx : V l.map x sum = 0) i : c F e u i x - c F e i x = «Z» F e i x
  simpa only [c, Equiv.symm_apply_apply] using hC x G sumZ x hx i
  have delta x (hx : V l.map x sum = 0) d : c F σ d x - c d x = «Z» d x
  simpa  [next_eq] using arc x hx <| e.symm d
  let «R»  :=
    LinearMap.pi ν d if p d then LinearMap.proj d else c F rot d - c d
  have agree x d (hd : p d) : «R» x d = x d
  simp [«R»,hd]
  have grad x (hx : V l.map x sum = 0) d : c F rot d x - c d x = «R» x d
  by_cases hd : p d
  have hσ  := by simpa [fixed d hd] using choice d |>.imp And.left And.left
  simpa [hσ, z, hd, agree ..] using delta x hx d
  simp [«R»,hd]
  have edge d (hd : d ∉ l) :
      (Q x V l.map x sum = 0 → «R» x d = 0 ∧ «R» x F G.flip d = 0) ∨
      Q x V l.map x sum = 0 → «R» x d = c F G.flip d x - c d x ∧
        «R» x F G.flip d = c d x - c F G.flip d x
  have h := mt V mem d mpr hd
  have h'  := ν ht by
    apply h
    rwa [← G.flip_flip d, fixed _ ht]
  rcases choice d with hσ|hσ
  left; intro x hx
  simpa  [hσ.1,hσ.2,grad x hx,z,ite_eq_right h,ite_eq_right h'] using
    And.intro W delta x hx d <| delta x hx <| G.flip d
  right; grind
  have flow x (hx : V l.map x sum = 0) : G.Flow l <| «R» x
  constructor
  intro v
  simp  [← grad x hx, Finset.sum_sub_distrib]
  exact sub_eq_zero.mpr <| Equiv.sum_comp _ ν p c _ x
  intro d hd
  rcases edge d hd with h|h <;> simp [h x hx |>.1,h x hx |>.2]
  refine ⟨l,hl,mem,«R»,names x d hd agree x d <| mem d |>.mp hd,flow,J⟩
  intro x y hx hy
  let g d := (2*c d x + «R» x d)*«R» y d
  have neg d (hd : d ∉ l) : g F G.flip d = -g d
  rcases edge d hd with h|h <;>
    simp  [g,h x hx |>.1,h x hx |>.2,h y hy |>.1,h y hy |>.2] <;> ring
  rw [Net.totalFormula _ _ (c · x) F funext G grad x hx <| flow y hy,
    Fintype.sum_prod_type]
  apply sum_boundary_eq hl (μ d hd fixed d <| mem d |>.mp hd) neg |>.symm.trans
  rw [← sum_map_ite_filter p, ← auxLemma p, (by
    funext ; rw [z,z]; split <;> rfl : (if p · then pair .. else 0) = ν d («Z» d x, «Z» d
      y)), List.map_ofFn, List.map_ofFn,
      List.sum_ofFn]
  apply Eq.trans _ (area_formula _ _ (ν i c _ x)
        G arc x hx <| sumZ y hy).symm
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : p F e i
  · simp [g, z, h, agree x _ h, agree y _ h]
  · simp [z,h]
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
theorem HasOpenLift.assemblyStep : HasOpenLift where
  order «G» h «S» fixed := by
    obtain ⟨l,hl,mem,⟨r⟩⟩ := Map.exists_routing h «S» fixed
    use l.length, l.get, hl.injective_get
    simp [mem]
    simpa   using r.openLift hl
end OAI.NumberTheory.Transcendence.Tensor.Diagonal

/-! ## Contraction lemma

For the sparse-minor bound we need a linear version of patch replacement,
where each patch is collapsed to a single high-valence vertex. A low rank
bound (`Limited`) passes to the contracted graph with an appropriate choice
of cyclic words. -/

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Minor
variable {«V» I : Type}
def Skew (x : I → I → ℚ)  := R i j x j i = -x i j
def Balanced (l : I → List I) (x : I → I → ℚ)  := Q i V V l i map F x i sum = 0
def LowRank [Fintype I] (l : I → List I) («k» : ℕ)  :=
  ∃ r: (I → I → ℚ) →ₗ[ℚ] Fin «k» → ℚ,R x y Skew x → Skew y → Balanced l x → Balanced l y → r x = 0 →
    S i area (l i |>.map <| pair F x i F y i) = 0

theorem contraction [Finite «V»] [Fintype I] {«G» : Map «V»} {«k» } (hg : G.Limited «k»)
    p (hp : G.Part p) s :
    ∃ l : I → List I, (Q i l i |>.Nodup) ∧
      (R i j j ∈ l i ↔ (i,j) ∈ G.arcs p s) ∧ LowRank l «k» := by
  classical
  let := Fintype.ofFinite «V»
  obtain ⟨use,hu,hflip,he⟩ : ∃ use : Dart «V» → Prop,
    (Q d use d → (p d.1, p (G.flip d).1) ∈ G.arcs p s) ∧
    (Q d use d → use F G.flip d) ∧
    R i j (i, j) ∈ G.arcs p s →
      ∃! d, use d ∧ p d.1 = i ∧ p (G.flip d).1 = j
  classical
  -- Choose one dart in the increasing direction of each edge, then include its reverse.
  let e := Fintype.equivFin I
  choose f src tgt using names i j h (mem_arcs .. |>.mp h).2.2.2
  have rev i j (h : (i,j) ∈ G.arcs p s) : (j,i) ∈ G.arcs p s
  obtain ⟨hi,hj,ne,_⟩ := mem_arcs .. |>.mp h
  exact mem_arcs .. |>.mpr ⟨hj,hi,ne.symm,_,tgt _ _ h,by simp [src]⟩
  refine ⟨ν d ∃ i j h, e i < e j ∧ (d = f i j h ∨ d = G.flip W f i j h), J, J, J⟩
  rintro d ⟨i,j,h,_,rfl|rfl⟩ <;> simp only [flip_flip, src, tgt]
  assumption
  exact rev _ _ h
  rintro d ⟨i,j,h,lt,rfl|rfl⟩ <;> exact ⟨i,j,h,lt,by simp⟩
  intro i j hij
  rcases lt_or_gt_of_ne <| e.injective.ne (mem_arcs .. |>.mp hij).2.2.1 with h|h
  refine .intro _ ⟨⟨i,j,hij,h,.inl rfl⟩,src ..,tgt ..⟩ J
  grind [flip_flip]
  refine .intro _ ⟨⟨j,i,rev _ _ hij,h,.inr rfl⟩,tgt ..,by simp [src]⟩ J
  grind [flip_flip]
  let «W» i := {v // p v = i}
  let H i  := G.induce (p · = i)
  let emb i : Dart F «W» i → Dart «V» := onDart Subtype.val
  let tgt i d := p (G.flip <| emb i d).1
  have src i d : p (emb i d).1 = i := d.1.property
  have arc i d (hd : use <| emb i d) : (i, tgt i d) ∈ G.arcs p s
  grind
  have ne i d hd : tgt i d ≠ i :=
    (mem_arcs .. |>.mp <| arc _ _ hd).2.2.1.symm
  have fixed i d nd : V H i flip d = d :=
    G.induce_flip_of_neg _ _ nd
  choose b nod mem routing using ν i exists_routing F hp i _ μ d hd fixed i d <| ne i d hd

  let l i := b i |>.map <| tgt i
  refine ⟨l, J, J, J⟩
  intro i
  apply nod i |>.map_on
  intro d hd e he' eq
  have de := mem .. |>.mp hd
  have same := (he _ _ <| arc i d de).unique
    ⟨de,src ..,rfl⟩
    <| receipt (mem .. |>.mp he') Res src eq.symm
  exact Prod.ext F Subtype.ext G congrArg Prod.fst same <| congrArg (·.2) same
  intro i j
  constructor
  grind
  intro h
  obtain ⟨d,⟨hd,eq,eq'⟩,_⟩ := he i j h
  exact List.mem_map.mpr receipt (mk d.1 eq, d.2) (mem .. |>.mpr hd) eq'
  let r i  := routing i |>.some
  let inpt i (x : I → I → ℚ) d := x i <| tgt i d
  let piece i  := r i |>.route.comp
    (⟨mk F inpt i μ _ _ rfl, μ _ _ rfl⟩ : (I → I → ℚ) →ₗ[ℚ] Dart _ → ℚ)
  let «mk» (d : Dart «V») : Dart <| «W» <| p d.1 := (.«mk» _ rfl,d.2)
  let liftX  := LinearMap.pi ν d V LinearMap.proj F «mk» d comp <| piece _
  have restrict x i d : liftX x G emb i d = piece i x d
  obtain ⟨⟨⟩,q⟩ := d
  subst i
  rfl
  have bal x (hx : Balanced l x) i  := by
    simpa  [l] using hx i
  have flow x (sk : Skew x) (hx : Balanced l x) : G.Flow [] <| liftX x
  have localFlow i  := r i |>.flow _ <| bal _ hx _
  have value d hd : liftX x d = x _ F p (G.flip d).1 :=
    r _ |>.agree _ _ <| mem .. |>.mpr hd
  have zer d hd (cut : p (G.flip d).1 ≠ p d.1) : liftX x d = 0 :=
    localFlow _ |>.zero _ G mt (mem ..).mp hd <| fixed _ _ cut

  constructor
  exact ν v localFlow _ |>.sum _
  intro d _
  by_cases hd : use d
  simpa  [value _ <| hflip d hd, value d hd] using sk ..
  by_cases cut : p (G.flip d).1 ≠ p d.1
  rw [zer _ (ν h by
    apply hd
    simpa using hflip _ h : ¬use F G.flip d) <| by simpa using cut.symm, zer _ hd cut, neg_zero]
  rw [← (by
    rw [G.induce_flip_of_pos _ _ <| not_not.mp cut] : emb _ w V H _ flip «mk» d = G.flip d),
      restrict]
  exact localFlow _ |>.neg _ <| mt (mem ..).mp hd
  obtain ⟨test,htest⟩ := hg
  use test.comp liftX
  intro x y sx sy hx hy ker
  rw [← htest _ (flow x sx hx |>.pair <| flow y sy hy) ker, totalArea_eq, ← Fintype.sum_fiberwise p]
  apply Finset.sum_congr rfl
  intro i _
  calc
    _ = totalArea G pair G piece i x G piece i y := List.map_map ▸ (r i |>.area_eq _ _ W bal _ hx i
      <| bal _ hy i).symm
    _ = totalArea (pair _ _ ∘ emb i) := by
      congr 1
      funext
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
def slots (c : I → Fin 3) (i : I) : List I → ℕ
  | [] => 0
  | [_] => 0
  | a :: b :: l =>
    slots c i l + if c i = 0 ∧ c a = 1 ∧ c b = 2 then 1 else 0

theorem slots_vanish c (i : I) (h : c i ≠ 0) :
    Q l slots c i l = 0
  | [] => rfl
  | [_] => rfl
  | a :: b :: l => by simp [slots, h, slots_vanish ..]

section
variable [Fintype I] [DecidableEq I]
open Finset
theorem colors_count i a b : i ≠ a → i ≠ b → a ≠ b → Fintype.card (I → Fin 3) ≤
      27 * ∑ c : I → Fin 3, if c i = 0 ∧ c a = 1 ∧ c b = 2 then 1 else 0 := by
  intro ia ib ab
  let success (c : I → Fin 3) := c i = 0 ∧ c a = 1 ∧ c b = 2
  let force (c : I → Fin 3) j :=
    if j = i then 0 else if j = a then 1 else if j = b then 2 else c j
  have forced c : success <| force c
  simp [success,force,ia.symm,ib.symm,ab.symm]
  let f c : (Fin 3 × Fin 3 × Fin 3) × Subtype success :=
    ((c i,c a,c b),mk _ forced c)
  simpa [Fintype.card_subtype] using Fintype.card_le_of_injective f <| by
    intro c d h
    simp [f] at h
    funext j
    have e := congrFun h.2 j
    grind

theorem slots_many i : Q l l.Nodup → i ∉ l →
    Fintype.card (I → Fin 3) * l.length ≤
      54 * ∑ c : I → Fin 3, slots c i l + Fintype.card (I → Fin 3)
  | [], _, _ => by simp
  | [_], _, _ => by simp
  | a :: b :: l, nod, hi => by
    simp at nod hi
    have prev := slots_many i l nod.2.2 hi.2.2
    simp only [List.length_cons, slots, sum_add_distrib]
    linarith [colors_count i a b hi.1 hi.2.1 nod.1.1]
end

structure RowOk (c : I → Fin 3) (l : List I) {n }
    (r : (Fin n → ℚ) →ₗ[ℚ] I → Plane)  where
  green t j : c j ≠ 1 → (r t j).1 = 0
  blue t j : c j ≠ 2 → (r t j).2 = 0
  outside t j : j ∉ l → r t j = 0
  diagonal t : (l.map <| r t).sum.1 = (l.map <| r t).sum.2
  area_sq t : area w l.map r t = S «k» t «k» ^ 2

theorem RowOk.skip {c l n } {r : (Fin n → ℚ) →ₗ[ℚ] I → Plane}
    (h : RowOk c l r) a (ha : a ∉ l) : RowOk c (a::l) r where
  green := h.green
  blue := h.blue
  outside t j hj := h.outside t j (hj <| .«tail» a ·)
  diagonal t := by simpa [h.outside t a ha] using h.diagonal t
  area_sq t := by simpa [h.outside t a ha] using h.area_sq t

theorem row_push {c l n } {r : (Fin n → ℚ) →ₗ[ℚ] I → Plane}
    (h : RowOk c l r) a b : a ∉ l → b ∉ l → c a = 1 → c b = 2 → ∃ r' : (Fin u n → ℚ) →ₗ[ℚ] I →
        Plane, RowOk c (a::b::l) r' :=
  by
  intro ha hb g bl
  classical
  let «tail» : (Fin _ → ℚ) →ₗ[ℚ] Fin n → ℚ :=
    mk ⟨μ t «k» t k.succ, μ _ _ rfl⟩ μ _ _ rfl
  let h₀ : (Fin u n → ℚ) →ₗ[ℚ] ℚ := LinearMap.proj 0
  let r'  := LinearMap.pi ν j if j = a then h₀.prod 0 else if j = b then (0 : _ →ₗ[ℚ] ℚ).prod h₀
      else LinearMap.proj j |>.comp <| r.comp «tail»
  have at_j t j : r' t j =
      if j = a then (t 0,0) else if j = b then (0,t 0) else r F «tail» t j
  simp  [r', LinearMap.pi_apply]
  split_ifs <;> rfl
  have map_eq t : (a::b::l).map F r' t = (t 0,0) :: (0,t 0) :: l.map w r «tail» t
  have : l.map F r' t = l.map _ :=
    List.map_congr_left μ j hj by
      rw [at_j, ite_eq_right <| by grind, ite_eq_right <| by grind]
  simp [at_j,(by rintro rfl; simp [g] at bl : a ≠ b).symm,this]
  use r'
  constructor
  grind [h.green]
  grind [h.blue]
  grind [h.outside]
  simp [map_eq, h.diagonal]

  intro t
  rw [map_eq, area_cons, area_cons, h.area_sq, Fin.sum_univ_succ]
  have : Q j t _ = «tail» t j := k rfl
  simp [this, wedge, h.diagonal]
  ring

theorem rows c i : Q l l.Nodup →
    ∃ r : (Fin W slots c i l → ℚ) →ₗ[ℚ] I → Plane, RowOk c l r
  | [], _ => by rw [slots]; refine ⟨0, J, J, J, J, J⟩ <;> simp
  | [_], _ => by rw [slots]; refine ⟨0, J, J, J, J, J⟩ <;> simp
  | a::b::l, nod => by
    obtain ⟨ha,hb,nod⟩ := List.nodup_cons.mp nod |>.imp_right List.nodup_cons.mp
    obtain ⟨r,h⟩ := rows c i l nod
    rw [slots]
    by_cases success : c i = 0 ∧ c a = 1 ∧ c b = 2
    exact ite_eq_left success ▸ row_push h _ _ (ha <| .«tail» _ ·) hb success.2.1 success.2.2
    exact ite_eq_right success ▸ mk r h.skip b hb |>.skip a ha

def checks (s : Finset I) (l : I → List I) : (I → I → ℚ) →ₗ[ℚ] ↥s → ℚ where
  toFun x i := V V l i map F x i sum
  map_add' _ _ := funext k List.sum_map_add
  map_smul' _ _ := funext k List.sum_map_mul_left ..

variable [Fintype I]

open Finset
theorem length_bound (s : Finset I) l (hn : Q i l i |>.Nodup) (hloop : Q i i ∉ l i)
    (off : ∀ i ∉ s, l i = []) «k» : LowRank l «k» → S i V l i length ≤ 200*B s.card «k» := by
  intro low
  classical
  rw [← sum_subset s.subset_univ  names i _ hi by simp [off i hi]]
  apply Nat.le_of_mul_le_mul_left _ <| Fintype.card_pos (α := I → Fin 3)
  have lo := sum_le_sum (s := s) μ i _ slots_many i _ F hn i <| hloop i
  rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_comm, sum_const] at lo
  have hi := sum_le_sum (s := univ) μ c _ sum_le_sum_of_subset s.subset_univ |>.trans <| (by
      have auxLemma {x y } (l : List I) (h : x = 0 ∨ y = 0) :
        area F l.map G pair x y = 0
      induction l with
      | nil => rfl
      | cons a l ih =>
        rw [List.map_cons, area_cons, ih, list_sum_pair]
        rcases h with rfl|rfl <;> simp [wedge,Pi.zero_def]
      classical
      obtain ⟨test,htest⟩ := low
      choose r hr using ν i rows c i _ <| hn i
      let «w» i j : ((i : I) → Fin W slots c i F l i → ℚ) →ₗ[ℚ] Plane := LinearMap.proj j |>.comp <|
          r
        i |>.comp <| LinearMap.proj i

      let «X»  :=
        LinearMap.pi ν i LinearMap.pi ν j LinearMap.fst .. |>.comp <| «w» i j - «w» j i
      let Y  :=
        LinearMap.pi ν i LinearMap.pi ν j LinearMap.snd .. |>.comp <| «w» i j - «w» j i
      suffices inj : Function.Injective <| (checks s l |>.comp «X» |>.prod <|
          checks s l |>.comp Y).prod <|
        test.comp «X» by
        have := LinearMap.finrank_le_finrank_of_injective inj
        rw [Module.finrank_pi_fintype] at this
        simpa
      refine LinearMap.ker_eq_bot.mp <| LinearMap.ker_eq_bot'.mpr μ t ht J
      have bal x (h : checks s l x = 0) : Balanced l x
      intro i
      by_cases hi : i ∈ s
      exact congrFun h mk i hi
      rw [off i hi]; rfl
      have xij i j : «X» t .. = (r i F t i j).1 - (r j F t j i).1 := rfl
      have yij i j : Y t .. = (r i F t i j).2 - (r j F t j i).2 := rfl
      change ((checks s l _, checks s l _), test _) = ((0,0),0) at ht
      simp only [Prod.mk.injEq] at ht
      have he := htest _ _
        μ i j by simp [xij] μ i j by simp [yij]
        G bal _ ht.1.1 G bal _ ht.1.2 ht.2

      have ar i : area F V l i map G pair G «X» t i G Y t i = S j t i j ^ 2
      by_cases hi : c i = 0
      rw [(by
        funext j
        simp [pair, xij, yij, hr j |>.green _ _ (by simp [hi] : c i ≠ 1),
          hr j |>.blue _ _ (by simp [hi] : c i ≠ 2)] : pair _ _ = r i F t i), hr i |>.area_sq]
      have ti : t i = 0 := funext ν j by
        have := j.isLt
        have := slots_vanish c i hi <| l i
        omega
      rw [auxLemma]
      simp [ti]
      by_cases g : c i = 1
      exact .inr <| funext ν j by simp [yij, ti, hr j |>.blue _ _ <| show c i ≠ 2 by simp [g]]
      exact .inl <| funext ν j by simp [xij, ti, hr j |>.green _ _ g]
      simp_rw [ar] at he
      funext i j
      exact sq_eq_zero_iff.mp <| (Finset.sum_eq_zero_iff_of_nonneg
        μ _ _ sq_nonneg _).mp W (Finset.sum_eq_zero_iff_of_nonneg
        μ _ _ Finset.sum_nonneg μ _ _ sq_nonneg _).mp he i F Finset.mem_univ _ j <|
          Finset.mem_univ _ : S i slots c i F l i ≤ s.card + s.card + «k»)
  rw [sum_const, card_univ] at hi
  grind
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Minor

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
open Finset Map
theorem SparseGenus.assemblyStep : SparseGenus where
  sparse := by
    intro «V» _ «G» «k» hg I _ p hp s
    classical
    let := Fintype.ofFinite I
    obtain ⟨l,nod,mem,low⟩ := Minor.contraction hg p hp s
    have hloop i : i ∉ l i
    simp [mem]
    have off i (hi : i ∉ s) : l i = []
    simp [List.eq_nil_iff_forall_not_mem, mem, hi]
    apply le_trans _ <| Minor.length_bound s l nod hloop off «k» low
    apply le_of_eq
    calc
      _ = S x if x ∈ G.arcs p s then 1 else 0 := by rw [sum_ite_mem]; simp
      _ = S i V l i length := by
        rw [Fintype.sum_prod_type]
        apply sum_congr rfl
        intro i _
        rw [sum_boole, show univ.filter _ = V l i toFinset by
            ext j; simpa only [mem_filter, mem_univ, true_and, List.mem_toFinset]
              using mem .. |>.symm,
          List.toFinset_card_of_nodup <| nod i, Nat.cast_id]
