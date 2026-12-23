-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Transcendence.Tensor.Layout.Restrictions
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
open Tensor
open scoped Classical
variable {K «S» S' S'' I «X» Y} [Field K]
/-- A raw tensor. -/
structure Raw (K «S» : Type) [Field K] where
  «X» : Type
  [finite : Finite «X»]
  lay : Layout «S» «X»
  val : «X» → K
attribute [instance] Raw.finite
variable {r s t : Raw K «S»}
namespace Raw
abbrev of [Finite «X»] (L : Layout «S» «X») («T» : «X» → K) : Raw K «S» := .«mk» «X» L «T»
def Iso (r s : Raw K «S»)  := ∃ e : r.X ≃ s.X, r.lay.Local s.lay e ∧ Q x r.val x = s.val F e x

lemma Iso.symm (h : Iso r s) : Iso s r :=
  let receipt e he hv := h
  receipt e.symm he.symm by
    intro x
    rw [hv, e.apply_symm_apply]

lemma Iso.zero : Iso r s → s.val = 0 → r.val = 0 := μ h z let receipt _ _ hv := h
  funext ν x by rw [hv, z]; rfl

def Rel (r s : Raw K «S») := Iso r s ∨ r.val = 0 ∧ s.val = 0
def Rel.zero (h : Rel r s) (z : s.val = 0) := h.elim (·.zero z) And.left

lemma Rel.symm (h : Rel r s) : Rel s r := h.imp Iso.symm And.symm

def isoSetoid K «S» [Field K] : Setoid <| Raw K «S» := ⟨Rel, ν r .inl
    <| receipt F Equiv.refl _ r.lay.local_id k rfl, Rel.symm, μ h g by
  rcases g with g|⟨z,z'⟩
  exact h.imp (ν i let receipt e he hv := i
    let receipt f hf hw := g
    receipt F e.trans f F hf.comp he ν x hv x |>.trans <| hw _) ν zz mk zz.1 g.symm.zero zz.2
  exact .inr mk F h.zero z z'⟩
end Raw

/-- Object (modulo local permutations, or both zero). -/
def Obj K «S» [Field K] := Quotient <| Raw.isoSetoid K «S»
def Raw.obj (r : Raw K «S») : Obj K «S» := Quotient.mk _ r
lemma Raw.obj_eq : r.obj = s.obj ↔ Raw.Rel r s :=
  mk Quotient.exact @Quotient.sound _ Res Raw.isoSetoid r s

@[elab_as_elim]
lemma Obj.induct {motive : Obj .. → Prop} (o : Obj K «S») («mk» : Q r motive <| Raw.obj r) :
    motive o := Quotient.inductionOn o «mk»
lemma Obj.exists_rep o : ∃ r : Raw K «S», r.obj = o := Quotient.mk_surjective o

/-! ### Commutative monoid -/

abbrev Raw.one K «S» [Field K] : Raw K «S» := .of G .subsingle «S» Unit k 1
abbrev Raw.prod (r s : Raw K «S») : Raw K «S» := .of F r.lay.prod s.lay <| tmul r.val s.val
lemma Raw.prod_zero_left : r.val = 0 → V r.prod s val = 0 := by
  intro z
  funext x
  simp [z]

lemma Raw.prod_zero_right : s.val = 0 → V r.prod s val = 0 := by
  intro z
  funext x
  simp [z]

instance : One <| Obj K «S» := ⟨Raw.one .. |>.obj⟩
instance : Mul <| Obj K «S» where
  mul := Quotient.lift₂ (μ r s r.prod s |>.obj) <| by
    intro r s r' s' h g
    rw [Raw.obj_eq]
    rcases h with ⟨e,he,hv⟩ | ⟨a,b⟩
    rcases g with ⟨f,hf,hw⟩ | ⟨a,b⟩
    exact .inl ⟨e.prodCongr f, fun i _ _ h => mk G he i h.1 hf i h.2,
      ν x congrArg₂ _ F hv x.1 <| hw x.2⟩
    exact .inr mk F Raw.prod_zero_right a Raw.prod_zero_right b
    exact .inr mk F Raw.prod_zero_left a Raw.prod_zero_left b

@[simp] lemma Raw.one_obj : X Raw.one K «S» obj = 1 := rfl
@[simp] lemma Raw.prod_obj (r s : Raw K «S») : V r.prod s obj = r.obj * s.obj := rfl
instance : CommMonoid <| Obj K «S» where
  one_mul x := by
    obtain ⟨r, rfl⟩ := x.exists_rep
    rw [← Raw.one_obj, ← Raw.prod_obj, Raw.obj_eq]
    exact .inl receipt Res Equiv.uniqueProd (fun _ _ _ h => h.2) ν x one_mul _
  mul_one x := by
    obtain ⟨r, rfl⟩ := x.exists_rep
    rw [← Raw.one_obj, ← Raw.prod_obj, Raw.obj_eq]
    exact .inl receipt Res Equiv.prodUnique (fun _ _ _ h => h.1) ν x mul_one _
  mul_comm x y := by
    obtain ⟨r, rfl⟩ := x.exists_rep
    obtain ⟨s, rfl⟩ := y.exists_rep
    rw [← Raw.prod_obj, ← Raw.prod_obj, Raw.obj_eq]
    exact .inl receipt Res Equiv.prodComm (fun _ _ _ h => mk h.2 h.1) ν x mul_comm ..
  mul_assoc x y z := by
    obtain ⟨r, rfl⟩ := x.exists_rep
    obtain ⟨s, rfl⟩ := y.exists_rep
    obtain ⟨t, rfl⟩ := z.exists_rep
    simp  [← Raw.prod_obj, Raw.obj_eq]
    exact .inl receipt Res Equiv.prodAssoc (fun _ _ _ h => receipt h.1.1 h.1.2 h.2) ν x mul_assoc ..

namespace Raw
section
variable [Fintype I] («R» : I → Raw K «S»)
abbrev pi : Raw K «S» :=
  .of (.pi («R» · |>.lay)) <| tpi («R» · |>.val)
@[simp] lemma pi_obj : V pi «R» obj = ∏ i, V «R» i obj := by
  classical
  induction hn : Fintype.card I using Nat.strong_induction_on generalizing I with
  | h n ih =>
    rcases isEmpty_or_nonempty I with he | ⟨⟨i⟩⟩
    rw [Fintype.prod_empty, ← one_obj, obj_eq]
    exact .inl receipt Res Equiv.ofUnique (fun _ _ _ _ => trivial) ν x Fintype.prod_empty ..
    let «T» (j : {j // j ≠ i}) := «R» j
    rw [Fintype.prod_eq_mul_prod_subtype_ne .., ← ih _ (hn ▸ Fintype.card_subtype_lt   <|
      not_not.mpr rfl) «T» rfl, ← prod_obj, obj_eq]
    exact .inl receipt Res Equiv.piSplitAt
        (fun _ _ _ h => mk F h i k h _) ν x Fintype.prod_eq_mul_prod_subtype_ne ..
end

variable (r : Raw K «S»)
abbrev power n := pi fun _ : Fin n => r
@[simp] lemma power_obj n : V r.power n obj = r.obj ^ n := by
  simp

/-! ### Mapping sites -/

abbrev map (f : «S» → S') (r : Raw K «S») : Raw K S' := .of F r.lay.map f r.val
lemma map_prod (f : «S» → S') (r s : Raw K «S») : map f F r.prod s = V r.map f prod F s.map f :=
  congrArg (of · _) <| Layout.map_prod ..
lemma map_one f : map f G one K «S» = one K S' := by
  apply congrArg (of · _)
  ext
  simp

lemma map_map f (g : S' → S'') (r : Raw K «S») : V r.map f map g = r.map (g ∘ f) :=
  congrArg (of · r.val) (Layout.map_comp ..).symm
lemma map_id : r.map id = r := congrArg (of · r.val) <| Layout.map_id _

end Raw

abbrev Raw.zero K «S» [Field K] : Raw K «S» := .of G .subsingle «S» Unit 0
instance : Zero <| Obj K «S» := ⟨Raw.zero .. |>.obj⟩

lemma Raw.obj_zero : r.obj = 0 ↔ r.val = 0 := by
  have auxLemma : X Raw.zero K «S» obj = 0 := rfl
  rw [← auxLemma, obj_eq]
  use ν h h.zero rfl, (.inr ⟨·,rfl⟩)

lemma Raw.obj_ne : r.obj ≠ 0 ↔ r.val ≠ 0 := not_congr Raw.obj_zero
lemma Raw.exists_ne : r.obj ≠ 0 → E i r.val i ≠ 0 := by
  intro h
  by_contra! g
  exact h <| obj_zero.mpr <| funext g

lemma Raw.iso_of (h : r.obj = s.obj) (z : r.obj ≠ 0) : r.Iso s :=
  obj_eq.mp h |>.resolve_right ν hz z <| obj_zero.mpr hz.1
instance : CommMonoidWithZero <| Obj K «S» where
  zero_mul x := by
    obtain ⟨r,rfl⟩ := x.exists_rep
    exact @Raw.obj_zero .. |>.mpr <| Raw.prod_zero_left rfl
  mul_zero x := by
    obtain ⟨r,rfl⟩ := x.exists_rep
    exact @Raw.obj_zero .. |>.mpr <| Raw.prod_zero_right rfl

instance : Nontrivial <| Obj K «S» :=
  receipt 1 0 ν h one_ne_zero <| congrFun (Raw.obj_zero (r := .one ..).mp h) ()
def Obj.map (f : «S» → S') : Obj K «S» →*₀ Obj K S' where
  map_zero' := Raw.obj_zero.mpr rfl
  toFun := Quotient.lift (·.map f |>.obj)
    names r s h Raw.obj_eq.mpr <| h.imp (ν i let receipt e he hv := i
      receipt e F he.map f hv) id
  map_one' := congrArg Raw.obj <| Raw.map_one f
  map_mul' x y := by
    obtain ⟨r, rfl⟩ := x.exists_rep
    obtain ⟨s, rfl⟩ := y.exists_rep
    exact congrArg Raw.obj <| Raw.map_prod ..

section
variable (f : «S» → S')
@[simp] lemma Raw.map_obj (r : Raw K «S») : V r.map f obj = Obj.map f r.obj := rfl
lemma Obj.map_map f (g : S' → S'') (x : Obj K «S») : map g G map f x = map (g ∘ f) x := by
  obtain ⟨r, rfl⟩ := x.exists_rep
  exact congrArg Raw.obj <| Raw.map_map ..

lemma Obj.map_id (x : Obj K «S») : map id x = x := by
  obtain ⟨r, rfl⟩ := x.exists_rep
  exact congrArg Raw.obj <| Raw.map_id r

instance : NoZeroDivisors <| Obj K «S» where
  eq_zero_or_eq_zero_of_mul_eq_zero {x y} h := by
    obtain ⟨r,rfl⟩ := x.exists_rep
    obtain ⟨s,rfl⟩ := y.exists_rep
    rw [← Raw.prod_obj,Raw.obj_zero] at h
    by_contra! g
    obtain ⟨i,hi⟩ := Raw.exists_ne g.1
    obtain ⟨j,hj⟩ := Raw.exists_ne g.2
    exact mul_ne_zero hi hj <| congrFun h (i,j)

@[simp] lemma Obj.map_eq_zero (x : Obj K «S») : map f x = 0 ↔ x = 0 := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  rw [← Raw.map_obj, Raw.obj_zero, Raw.obj_zero]
end

/-! ### Restriction -/

lemma Raw.res_zero (r : Raw ..) : s.val = 0 → r.lay.Res r.val s.lay s.val := by
  intro z
  let := Fintype.ofFinite r.X
  rw [z]
  change r.lay.Res r.val s.lay k 0
  simpa using Layout.res_kernel r.val <| r.lay.prod s.lay |>.pure_const 0

lemma Raw.Rel.res (h : Rel r s) : r.lay.Res r.val s.lay s.val := by
  rcases h with i|z
  obtain ⟨e,a,h⟩ := i.symm
  simpa [funext h] using Layout.res_pull _ a
  exact Raw.res_zero r z.2

namespace Obj
/-- `x.Res y`: x restricts to y, supply to target. -/
def «Res» : Obj K «S» → Obj K «S» → Prop :=
  by
  apply Quotient.lift₂ fun r s : Raw .. => r.lay.Res r.val ..
  intro a b c d f g
  exact propext ⟨ν h f.symm.res.trans h |>.trans g.res,
    ν h f.res.trans h |>.trans g.symm.res⟩

variable {x y z a b : Obj K «S»}
lemma res_obj : r.obj.Res s.obj ↔ r.lay.Res r.val s.lay s.val := Iff.rfl
@[refl] lemma Res.refl (x : Obj K «S») : x.Res x := by
  induction x using Obj.induct
  exact res_obj.mpr <| Layout.res_refl ..

@[trans] lemma Res.trans : x.Res y → y.Res z → x.Res z := by
  intro h g
  induction x using Obj.induct; induction y using Obj.induct; induction z using Obj.induct
  exact res_obj.mpr <| res_obj.mp h |>.trans <| res_obj.mp g

lemma Res.zero (x : Obj K «S») : x.Res 0 := by
  induction x using Obj.induct
  exact Raw.res_zero _ rfl

lemma Res.mul : x.Res y → a.Res b → (x * a).«Res» M y b := by
  intro h g
  induction x using Obj.induct; induction y using Obj.induct
  induction a using Obj.induct; induction b using Obj.induct
  exact res_obj.mp h |>.tmul <| res_obj.mp g

lemma Res.ne : x.Res y → y ≠ 0 → x ≠ 0 := by
  rintro h hy rfl
  obtain ⟨r,rfl⟩ := y.exists_rep
  obtain ⟨_,_,e⟩ := h
  exact hy <| Raw.obj_zero.mpr <| funext ν i by rw [e]; simp

lemma Res.pure : x ≠ 0 → r.lay.Pure r.val → x.Res r.obj := by
  intro hx h
  obtain ⟨s,rfl⟩ := x.exists_rep
  obtain ⟨i,hi⟩ := Raw.exists_ne hx
  rw [res_obj]
  have eq : r.val = ν j s.val i * ((s.val i)⁻¹ * r.val j) := by
    funext j; rw [mul_inv_cancel_left₀ hi]
  rw [eq]
  exact Layout.res_pull_mul (f := Function.const _ i) s.val (fun «k» _ _ _ => s.lay.refl «k» i)
    <| r.lay.pure_const _ |>.mul h

lemma Res.one (hx : x ≠ 0) : x.Res 1 := Res.pure  hx <| Layout.pure_const ..
section
variable (h : x.Res y)
include h
lemma Res.map (f : «S» → S') : Obj.map f x |>.«Res» <| Obj.map f y := by
  induction x using Obj.induct; induction y using Obj.induct
  exact res_obj.mp h |>.map f

lemma Res.pow n : x^n |>.«Res» <| y^n := by
  induction n with
  | zero => rw [pow_zero,pow_zero]
  | succ n ih => exact ih.mul h
end

/-! ### Supports -/

section
variable (x : Obj K «S»)
def supp := if x = 0 then ∅ else Quotient.out x |>.lay.supp
lemma supp_obj : r.obj ≠ 0 → r.obj.supp = r.lay.supp := by
  intro hr
  obtain ⟨e,he,_⟩ := Raw.iso_of V Quotient.out_eq r.obj symm hr
  rw [supp, ite_eq_right hr, Layout.local_equiv_iff e |>.mp he, Layout.supp_comap]

lemma finite_supp : x.supp.Finite := by
  unfold supp
  split
  exact Set.finite_empty
  exact Layout.finite_supp _
end

/-- The support of a factor of a nonzero product is visible in the product
by fixing any coordinate of the other factor. -/
lemma supp_of_dvd : y ≠ 0 → x ∣ y → x.supp ⊆ y.supp := by
  rintro hy ⟨z,rfl⟩
  obtain ⟨r,rfl⟩ := x.exists_rep
  obtain ⟨s,rfl⟩ := z.exists_rep
  rw [supp_obj <| left_ne_zero_of_mul hy, ← Raw.prod_obj, supp_obj <| by rwa []]
  obtain ⟨j,_⟩ := Raw.exists_ne <| right_ne_zero_of_mul hy
  exact fun _ receipt «u» v h => receipt («u»,j) (v,j) ν a h a.1

lemma supp_of_dvd_map {f } {y : Obj K S'} : x ≠ 0 → y ∣ map f x → y.supp ⊆ Set.range f := by
  intro hx h
  apply supp_of_dvd (by simpa ) h |>.trans
  obtain ⟨r,rfl⟩ := x.exists_rep
  rw [← Raw.map_obj, supp_obj <| by simpa ]
  exact Layout.supp_map .. |>.subset.trans <| Set.image_subset_range ..

lemma map_congr {f g : «S» → S'} : Set.EqOn f g x.supp → map f x = map g x := by
  intro h
  by_cases z : x = 0
  simp [z]
  obtain ⟨r,rfl⟩ := x.exists_rep
  rw [supp_obj z] at h
  exact congrArg (Raw.of · r.val |>.obj) <| r.lay.map_congr h
end Obj

/-! ### Wires and labels -/

namespace Raw
variable (K)
section
variable (a b : «S»)
abbrev edge «X» [Finite «X»] : Raw K «S» := .of W .wire a b «X» <| wire «X» K

@[simp]
lemma edge_ne «X» [Finite «X»] [Nonempty «X»] : (edge K a b «X»).obj ≠ 0 := by
  rw [obj_ne]
  intro h
  have g := congrFun h (Classical.arbitrary «X», Classical.arbitrary «X»)
  simp [wire] at g
end

variable (a b : «S») [Finite «X»]
lemma map_edge (f : «S» → S') : (edge K a b «X»).map f = edge K F f a F f b «X» := by simp
lemma edge_equiv [Finite Y] : «X» ≃ Y → (edge K a b «X»).obj = (edge K a b Y).obj := by
  intro e
  refine obj_eq.mpr <| .inl ⟨e.prodCongr e,
    fun _ _ _ h => ⟨(congrArg e <| h.1 ·), (congrArg e <| h.2 ·)⟩, J⟩
  simp [wire]

lemma edge_pow n : (edge K a b «X»).obj ^ n = (edge K a b <| Fin n → «X»).obj := by
  rw [← power_obj, obj_eq]
  refine .inl receipt Res Equiv.arrowProdEquivProdArrow (fun _ _ _ h => ⟨ν g funext ν i h i |>.1 g,
      ν g funext ν i h i |>.2 g⟩) J
  simp [wire, Finset.prod_boole, funext_iff]

variable [Finite I]
variable (f : I → «S»)
abbrev label «X» [Finite «X»] : Raw K «S» := .of G .shared f «X» <| shared I «X» K
@[simp] lemma label_ne «X» [Finite «X»] [Nonempty «X»] : (label K f «X»).obj ≠ 0 := by
  rw [obj_ne]
  intro h
  have g := congrFun h k Classical.arbitrary «X»
  simp [shared] at g

lemma map_label (g : «S» → S') (f : I → «S») : (label K f «X»).map g = label K (g ∘ f) «X» := by
  simp [Layout.shared]

lemma label_pow n : (label K f «X»).obj ^ n = (label K f <| Fin n → «X»).obj := by
  rw [← power_obj, obj_eq]
  refine .inl ⟨Equiv.piComm _, fun _ _ _ h i g => funext (h · i g), J⟩
  intro p
  simp [shared, Finset.prod_boole, funext_iff]
  exact if_congr (forall_comm.trans <| forall_congr' k forall_comm) rfl rfl
