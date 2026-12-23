import OAI.NumberTheory.Beal.Cone.Geometry
import OAI.NumberTheory.Beal.Cone.PriceModel
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.View.Pure
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.View.Push
-- From OAI/NumberTheory/Beal/Cone/Family.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
-- From OAI/NumberTheory/Beal/Cone/AtSite.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
noncomputable section
namespace OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis Classical

/-- A family of placed tensors, indexed by assignments `X`,
sharing a single layout. -/
structure Fam (K «X» : Type) where
  idx : Type
  [finite : Finite idx]
  lay : Layout Plane idx
  coeff : «X» → idx → K
attribute [instance] Fam.finite
namespace Fam
variable {K K' «X» Y I}
variable (t : Fam K «X»)

/-- Pull back in assignments. -/
abbrev comap (f : Y → «X») : Fam K Y := .«mk» t.idx t.lay (t.coeff <| f ·)

/-- Change sites. -/
abbrev map (f : Plane → Plane) : Fam K «X» := .«mk» t.idx F t.lay.map f t.coeff

/-- Change coefficients. -/
abbrev mapCoeff (f : K → K') : Fam K' «X» := .«mk» t.idx t.lay μ x i f <| t.coeff x i
abbrev unit K «X» [One K] : Fam K «X» := receipt Unit Res .subsingle μ _ _ 1

/-- Place a list of observations, indexed by `I`, at a single site. -/
abbrev atom [Finite I] (a: Plane) (f : I → «X» → K) : Fam K «X» := receipt I G .atom a I μ x i f i x

abbrev basis [Zero K] [One K] [Finite I] (D : Layout Plane I) (e : «X» → I) : Fam K «X» :=
  .«mk» I D μ x i if e x = i then 1 else 0

/-- Place taps as specified by a view. -/
abbrev view K [Zero K] [One K] [Finite «X»] («V» : View Plane «X») : Fam K «X» :=
  basis V.layout V.encode

/-- Juxtapose two families, sharing assignments. -/
abbrev tmul [Mul K] (t «u» : Fam K «X») : Fam K «X» :=
  receipt _ F t.lay.prod u.lay μ x p t.coeff x p.1 * u.coeff x p.2

abbrev tpi [Fintype I] [CommMonoid K] (t : I → Fam K «X») : Fam K «X» :=
  ⟨_, Layout.pi (t · |>.lay), μ x p ∏ i, V t i coeff x F p i⟩
section
variable [AddCommMonoid K]

/-- The total, intended for finite `X`. -/
def total (t : Fam K «X») : t.idx → K := (∑ᶠ x, t.coeff x ·)

theorem total_apply [Fintype «X»] (t : Fam K «X») i :
    t.total i = S x t.coeff x i := finsum_eq_sum_of_fintype _
end
variable [CommRing K] {«R»} {t «u» v : Fam K «X»}

/-- Simultaneous local simulation over `R`. -/
def Sim («R» : Subring K) (t «u» : Fam K «X»)  :=
  ∃ f : t.idx × u.idx → «R», V t.lay.prod u.lay Pure f ∧
    R x j u.coeff x j = ∑ᶠ i, t.coeff x i * f (i,j)

theorem sim_iff [Fintype t.idx] :
    t.Sim «R» «u» ↔ ∃ f : t.idx × u.idx → «R», V t.lay.prod u.lay Pure f ∧
      R x j u.coeff x j = S i t.coeff x i * f (i,j) := by
  simp only [Sim, finsum_eq_sum_of_fintype]

theorem Sim.trans : t.Sim «R» «u» → u.Sim «R» v → t.Sim «R» v := by
  intro h «k»
  let := Fintype.ofFinite t.idx
  let := Fintype.ofFinite u.idx
  rw [sim_iff] at h «k» ⊢
  obtain ⟨f, hf, e⟩ := h
  obtain ⟨g, hg, e'⟩ := «k»
  let localVal := (t.idx × v.idx) × u.idx
  let a (p : localVal) := (p.1.1, p.2)
  let b (p : localVal) := (p.2, p.1.2)
  refine receipt _ V V hf.pull (fun _ _ _ h => ⟨h.1.1,h.2⟩: t.lay.prod v.lay |>.prod u.lay
      |>.«Local»
    F t.lay.prod u.lay a) mul F hg.pull (fun _ _ _ h => ⟨h.2, h.1.2⟩ : t.lay.prod v.lay |>.prod
      u.lay |>.«Local» F u.lay.prod v.lay b) contract μ x j J
  simp only [e', e,  Finset.sum_mul, AddSubmonoidClass.coe_finsetSum, Subring.coe_mul,
    Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

theorem sim_pull e: u.lay.Local t.lay e → (R x j u.coeff x j = t.coeff x F e j) → t.Sim «R» «u»:= by
  intro hl hc
  let := Fintype.ofFinite t.idx
  refine sim_iff.mpr receipt _ G Layout.pure_eq F t.lay.local_fst u.lay w hl.comp t.lay.local_snd
      u.lay μ x j J
  simp [hc, apply_ite _]

@[refl] theorem sim_refl (t : Fam K «X») : t.Sim «R» t :=
  sim_pull id (fun _ _ _ h => h) μ _ _ rfl
section
variable (h : t.Sim «R» «u»)
include h

theorem Sim.comap (f : Y → «X») : t.comap f |>.Sim «R» <| u.comap f := by
  obtain ⟨«k»,hk,e⟩ := h
  use «k», hk, ν y e _

theorem Sim.map f : t.map f |>.Sim «R» <| u.map f := by
  obtain ⟨«k»,hk,e⟩ := h
  have hk' := hk.map f
  simp at hk'
  use «k»
end

theorem Sim.tmul {v «w» } : t.Sim «R» «u» → v.Sim «R» «w» → V t.tmul v Sim «R» F u.tmul «w» := by
  intro h «k»
  let := Fintype.ofFinite t.idx
  let := Fintype.ofFinite v.idx
  rw [sim_iff] at h «k» ⊢
  obtain ⟨f,hf,e⟩ := h
  obtain ⟨g,hg,d⟩ := «k»
  let D := t.tmul v |>.lay.prod V u.tmul «w» lay
  refine receipt _ w V hf.pull (fun _ _ _ h => ⟨h.1.1,h.2.1⟩: D.Local F t.lay.prod u.lay ν x
      (x.1.1,x.2.1)) mul hg.pull (fun _ _ _ h => ⟨h.1.2,h.2.2⟩: D.Local
        F v.lay.prod w.lay ν x (x.1.2,x.2.2)) μ x j J
  simp only [ Fintype.sum_prod_type, e, d, Finset.sum_mul_sum, Subring.coe_mul]
  grind

/-- The body is allowed to be dropped: can simulate the constant 1. -/
def Init «R»  (t : Fam K «X»)  := t.Sim «R» <| unit ..

theorem init_coord i (h : Q x t.coeff x i = 1) : t.Init «R» :=
  sim_pull _ (fun _ _ _ _ => t.lay.refl ..) μ x _ h x |>.symm
section
variable (h : t.Init «R»)
include h

theorem Init.tmul («k» : u.Init «R») : t.tmul «u» |>.Init «R» :=
  Sim.tmul h «k» |>.trans <| init_coord P()() k mul_one _
theorem Init.comap (f : Y → «X») : t.comap f |>.Init «R» := Sim.comap h f

theorem Init.map f : t.map f |>.Init «R» :=
  Sim.map h f |>.trans <| init_coord () k rfl
end

/-- Local reindexing gives simulation both ways. -/
theorem sim_equiv (e : t.idx ≃ u.idx) (hl : ∀ a i j, t.lay.rel a i j ↔ u.lay.rel a F e i F e j)
    (hc : R x i t.coeff x i = u.coeff x F e i) : t.Sim «R» «u» ∧ u.Sim «R» t := by
  use sim_pull e.symm J J
  exact sim_pull e (names _ _ _ hl .. |>.mp) hc
  intro
  grind
  grind
end Fam

/-- A leg. The requirement that `1` (constant one observation) be available allows
dropping a leg by a local map. Contains no bound on the magnitudes of observations.
Addition corresponds to juxtaposition, i.e., multiplication of modules. -/
@[ext] structure Leg (L : PriceModel) («X» : Type) where
  space : Submodule L.int <| «X» → L.K
  fg : space.FG
  one : 1 ∈ space
namespace Leg
variable {L } {«X» Y I «J» : Type}
instance : PartialOrder <| Leg L «X» := PartialOrder.lift space μ _ _ Leg.ext
theorem le_iff {«M» N : Leg L «X»} : «M» ≤ N ↔ M.space ≤ N.space := Iff.rfl

instance : Zero <| Leg L «X» :=
  .«mk» receipt 1 (by rw [Submodule.one_eq_span]; exact Submodule.fg_span_singleton _)
      Submodule.one_le.mp le_rfl

instance : Add <| Leg L «X» :=
  ⟨μ «M» N by
  use M.space * N.space, M.fg.mul N.fg
  simpa using Submodule.mul_mem_mul M.one N.one⟩
@[simp] theorem space_zero : (0 : Leg L «X»).space = 1 := rfl
@[simp] theorem space_add («M» N : Leg L «X») : («M» + N).space = M.space * N.space := rfl

instance : AddCommMonoid <| Leg L «X» where
  add_assoc «M» N «P» := Leg.ext <| mul_assoc ..
  zero_add «M» := Leg.ext <| one_mul M.space
  add_zero «M» := Leg.ext <| mul_one M.space
  add_comm «M» N := Leg.ext <| mul_comm M.space N.space
  nsmul := nsmulRec

instance : IsOrderedAddMonoid <| Leg L «X» where
  add_le_add_left _ _ h _ := Submodule.mul_le.mpr
    names _ hm _ Submodule.mul_mem_mul <| h hm
variable («M» : Leg L «X»)
@[simp] theorem nonneg : Z «M» := Submodule.one_le.mpr M.one

def precompHom (L : PriceModel) (g : Y → «X») : («X» → L.K) →ₐ[L.int] Y → L.K :=
  .pi (Pi.evalAlgHom _ _ <| g ·)

/-- Pull a leg back along a function on assignments. -/
def comap (g : Y → «X») : Leg L Y := ⟨M.space.map X precompHom L g toLinearMap,
    M.fg.map _,
    1, M.one, rfl⟩

theorem mem_comap {«M» : Leg ..} {g : Y → «X»} {f : Y → L.K} :
    f ∈ V M.comap g space ↔ ∃ «u» ∈ M.space, «u» ∘ g = f := Iff.rfl
@[simp] theorem comap_zero (g: Y → «X»): (0: Leg L «X»).comap g = 0:= Leg.ext <| Submodule.map_one _

@[simp] theorem comap_add («M» N: Leg L «X») (g: Y → «X»): («M» + N).comap g = M.comap g
    + N.comap g :=
  Leg.ext <| Submodule.map_mul ..

/-- `M` is generated by the observations `f`. -/
def Gen (f : I → «X» → L.K)  := Submodule.span L.int F Set.range f = M.space

def span L [Finite I] (f : I → «X» → L.K) : 1 ∈ Submodule.span L.int F Set.range f → Leg L «X» :=
  .«mk» _ <| Submodule.fg_span <| Set.finite_range f
theorem gen_span [Finite I] (f : I → «X» → L.K) h : span L f h |>.Gen f := rfl
variable {«M» N : Leg L «X»} {f : I → «X» → L.K} {g}
section
variable (h : M.Gen f)
include h
theorem Gen.mem i : f i ∈ M.space := h ▸ Submodule.subset_span mk _ rfl

theorem Gen.le («k» : Q i f i ∈ N.space) : «M» ≤ N := by
  rwa [le_iff, ← h, Submodule.span_le, Set.range_subset_iff]
theorem Gen.unique («k» : N.Gen f) : «M» = N := Leg.ext <| Eq.trans F Eq.symm h «k»
end

theorem exists_gen («M» : Leg ..) : ∃ (n : ℕ) (f : Fin n → «X» → L.K), M.Gen f :=
  Submodule.fg_iff_exists_fin_generating_family.mp M.fg

theorem Gen.add : M.Gen f → N.Gen g → («M» + N).Gen fun i : I × «J» => f i.1 * g i.2 := by
  have auxLemma  : («M» + N).space = M.space * N.space := rfl
  intro h «k»
  rw [Gen, auxLemma, ← h, ← «k», Submodule.span_mul_span, ← Set.image2_range]
  rfl

theorem Gen.comap (h : M.Gen f) (g : Y → «X») : M.comap g |>.Gen (f · ∘ g) := by
  unfold Gen Leg.comap
  dsimp
  rw [← h, Submodule.map_span, ← Set.range_comp]
  rfl

/-! ### A tap leg -/

def tapSpace (L : PriceModel) (v : «X» → Y) : Submodule L.int <| «X» → L.K where
  carrier := {f | (Q x f x ∈ L.int) ∧ R x x' v x = v x' → f x = f x'}
  zero_mem' := ⟨k L.int.zero_mem, names _ _ _ rfl⟩
  add_mem' hf hg := ⟨ν x L.int.add_mem F hf.1 x <| hg.1 x,
    names x x' h congrArg₂ (· + ·) W hf.2 x x' h <| hg.2 x x' h⟩
  smul_mem' a _ hf := ⟨(L.int.mul_mem a.2 <| hf.1 ·),
    names x x' h congrArg (a • ·) <| hf.2 x x' h⟩

theorem tapSpace_ind {v : «X» → Y} y : (if v · = y then 1 else 0) ∈ tapSpace L v := by
  constructor
  intro ; dsimp ; split <;> simp
  intro x x' h; dsimp ; rw [h]
variable [Finite «X»] {v : «X» → Y}

theorem tapSpace_span :
    Submodule.span L.int
      (Set.range fun i : Set.range v => (if v · = i then 1 else 0))
      = tapSpace L v := by
  apply le_antisymm
  rw [Submodule.span_le, Set.range_subset_iff]
  exact ν i tapSpace_ind _
  intro «u» hu
  let := Fintype.ofFinite <| Set.range v
  choose r hr using fun i : Set.range v => i.2
  let c i : L.int := mk w «u» r i hu.1 _
  refine Submodule.mem_span_range_iff_exists_fun _ |>.mpr mk c J
  funext x
  have eq (i : Set.range v) : v x = i ↔ Set.rangeFactorization .. = i :=
    ⟨(Subtype.ext ·), congrArg Subtype.val⟩
  simp [ eq]
  exact mul_one _ |>.trans <| hu.2 _ x <| hr _

/-- The leg tapping `v`. -/
def tap L (v : «X» → Y) : Leg L «X» := ⟨tapSpace L v,
    by rw [← tapSpace_span]; exact Submodule.fg_span <| Set.finite_range _,
    Function.const _ L.int.one_mem, names _ _ _ rfl⟩

theorem mem_tap {«u» } :
    «u» ∈ X tap L v space ↔ (Q x «u» x ∈ L.int) ∧ R x x' v x = v x' → «u» x = «u» x' := Iff.rfl

theorem gen_tap_range : tap L v |>.Gen fun i : Set.range v => (if v · = i then 1 else 0) :=
  tapSpace_span

theorem gen_tap : tap L v |>.Gen μ y x if v x = y then 1 else 0 := by
  apply le_antisymm
  rw [Submodule.span_le, Set.range_subset_iff]
  exact tapSpace_ind
  rw [← gen_tap_range]
  exact Submodule.span_mono <| Set.range_subset_iff.mpr ν i mk i.1 rfl
end Leg

/-- Bodies (finite families of placed tensors modulo mutual simulation).
We consider families that can be dropped by local integral maps, i.e.,
can produce constant one. -/
structure Body (L : PriceModel) «X» where
  lower : Set _
  principal : ∃ t : Fam L.K «X», lower = {s | t.Sim L.int s}
  init : Fam.unit .. ∈ lower
namespace Body
variable {L «X» Y «Z»}
  {b c  : Body L «X»} {t «u» : Fam L.K «X»}

/-- `b` is represented by `t`. -/
def Gen (b : Body ..) (t : Fam L.K «X») := b.lower = {s | t.Sim L.int s}
def out (b : Body L «X»)  := b.principal.choose
theorem out_gen (b : Body L «X») : b.Gen b.out := b.principal.choose_spec

theorem lower_injective : Function.Injective <| lower (L := L) («X» := «X») := by
  rintro ⟨⟩ ⟨⟩ h; cases h; rfl
instance : PartialOrder <| Body L «X» := PartialOrder.lift lower lower_injective
section
variable (h : b.Gen t)
include h
theorem Gen.mem : t ∈ b.lower := h ▸ Fam.sim_refl _

theorem Gen.sim (hu : «u» ∈ b.lower) : t.Sim L.int «u» := by
  rwa [h] at hu
theorem Gen.init : t.Init L.int := h.sim b.init

theorem Gen.le_iff («k» : c.Gen «u») : b ≤ c ↔ u.Sim L.int t := by
  change b.lower ⊆ c.lower ↔ _
  use (k.sim <| · h.mem)
  intro hs
  rw [h,«k»]
  exact k hs.trans

theorem Gen.eq_iff («k» : c.Gen «u») : b = c ↔ t.Sim L.int «u» ∧ u.Sim L.int t := by
  rw [le_antisymm_iff, h.le_iff «k», k.le_iff h, and_comm]
theorem Gen.unique («k» : c.Gen t) : b = c := lower_injective <| Eq.trans h <| Eq.symm «k»

theorem Gen.change (hs : t.Sim L.int «u») (hr : u.Sim L.int t) : b.Gen «u» := by
  rw [Gen,h]
  exact Set.ext k .intro hr.trans hs.trans

theorem Gen.reindex (e : t.idx ≃ u.idx)
    (hl : ∀ a i j, t.lay.rel a i j ↔ u.lay.rel a F e i F e j)
    (hc : R x i t.coeff x i = u.coeff x F e i) : b.Gen «u» :=
  h.change (Fam.sim_equiv e hl hc).1 (Fam.sim_equiv e hl hc).2
end
def ofFam L (t : Fam L.K «X») (h : t.Init L.int) : Body L «X» := .«mk» _ ⟨t,rfl⟩ h
theorem ofFam_gen h : ofFam L t h |>.Gen t := rfl

open OAI.NumberTheory.Beal.Cone.Fam in
instance : Zero <| Body L «X» := ⟨ofFam L _ (sim_refl _)⟩
theorem zero_gen : (0 : Body L «X»).Gen <| Fam.unit .. := rfl
@[simp] theorem nonneg (b : Body L «X») : Z b := zero_gen.le_iff b.out_gen |>.mpr b.out_gen.init
instance : Add <| Body L «X» := ⟨μ b c ofFam L _ <| b.out_gen.init.tmul c.out_gen.init⟩

theorem Gen.add (h : b.Gen t) («k» : c.Gen «u») : b + c |>.Gen <| t.tmul «u» :=
  (show b + c |>.Gen _ from rfl).change
    w V b.out_gen.sim h.mem tmul c.out_gen.sim k.mem
    <| h.sim b.out_gen.mem |>.tmul <| k.sim c.out_gen.mem

instance : AddCommMonoid <| Body L «X» where
  zero_add b := by
    apply V zero_gen.add b.out_gen eq_iff b.out_gen |>.mpr
    apply Fam.sim_equiv <| Equiv.uniqueProd ..
    intro a i j; exact and_iff_right trivial
    exact μ _ _ one_mul _
  add_zero b := by
    apply V b.out_gen.add zero_gen eq_iff b.out_gen |>.mpr
    apply Fam.sim_equiv <| Equiv.prodUnique ..
    intro a i j; exact and_iff_left trivial
    exact μ _ _ mul_one _
  add_assoc b c d :=
    (b.out_gen.add c.out_gen |>.add d.out_gen |>.eq_iff
      <| b.out_gen.add <| c.out_gen.add d.out_gen).mpr <|
      Fam.sim_equiv Res Equiv.prodAssoc (names _ _ _ and_assoc) μ _ _ mul_assoc ..
  add_comm b c :=
    V V b.out_gen.add c.out_gen eq_iff F c.out_gen.add b.out_gen mpr <|
      Fam.sim_equiv Res Equiv.prodComm (names _ _ _ and_comm) μ _ _ mul_comm ..
  nsmul := nsmulRec

instance : IsOrderedAddMonoid <| Body L «X» where
  add_le_add_left b c h d :=
    V V b.out_gen.add d.out_gen le_iff F c.out_gen.add d.out_gen mpr
      <| b.out_gen.le_iff c.out_gen |>.mp h |>.tmul <| Fam.sim_refl d.out
theorem le_add (b c : Body L «X») : b ≤ b + c := le_add_of_nonneg_right c.nonneg

/-- Pull back along an assignment map. -/
def comap (b : Body ..) (f : Y → «X»)  := ofFam L _ <| b.out_gen.init.comap f

theorem Gen.comap (h : b.Gen t) (f : Y → «X») : b.comap f |>.Gen <| t.comap f :=
  ofFam_gen _ |>.change (b.out_gen.sim h.mem |>.comap f) <| h.sim b.out_gen.mem |>.comap f

theorem comap_mono (h : b ≤ c) (f : Y → «X») : b.comap f ≤ c.comap f :=
  V V b.out_gen.comap f le_iff F c.out_gen.comap f mpr
    <| b.out_gen.le_iff c.out_gen |>.mp h |>.comap f

@[simp] theorem comap_zero (f : Y → «X») : (0 : Body L «X»).comap f = 0 :=
  zero_gen.comap f |>.unique zero_gen

@[simp] theorem comap_add (b c: Body L «X») (f : Y → «X») : (b+c).comap f = b.comap f + c.comap f :=
  b.out_gen.add c.out_gen |>.comap f |>.unique
    <| b.out_gen.comap f |>.add <| c.out_gen.comap f
@[simp] theorem comap_id (b : Body L «X») : b.comap id = b := b.out_gen.comap id |>.unique b.out_gen

@[simp] theorem comap_comap (b : Body L «X») f (g : «Z» → Y) :
    V b.comap f comap g = b.comap (f ∘ g) :=
  b.out_gen.comap f |>.comap g |>.unique <| b.out_gen.comap _

/-- Change sites. -/
def map (b : Body L «X») f   := ofFam L _ <| b.out_gen.init.map f

theorem Gen.map (h : b.Gen t) f : b.map f |>.Gen <| t.map f :=
  ofFam_gen _ |>.change (b.out_gen.sim h.mem |>.map f) <| h.sim b.out_gen.mem |>.map f

theorem map_mono (h : b ≤ c) f : b.map f ≤ c.map f :=
  V V b.out_gen.map f le_iff F c.out_gen.map f mpr
    <| b.out_gen.le_iff c.out_gen |>.mp h |>.map f
section
variable (b c )

@[simp] theorem add_map f : (b+c).map f = b.map f + c.map f := by
  apply b.out_gen.add c.out_gen |>.map f |>.unique
  simpa  [Fam.map] using b.out_gen.map f |>.add <| c.out_gen.map f

@[simp] theorem map_map  f g : V b.map f map g = b.map (g ∘ f) := by
  apply b.out_gen.map f |>.map g |>.unique
  simpa  [Fam.map,  Layout.map_comp] using b.out_gen.map <| g ∘ f

/-- Translate sites. -/
def shift  a   := b.map (· + a)

variable {b c} in
theorem shift_mono (h : b ≤ c) a : b.shift a ≤ c.shift a := map_mono h _

@[simp] theorem shift_zero  : b.shift 0 = b := by
  have auxLemma  : b.map id = b
  apply b.out_gen.map id |>.unique
  simpa  [Fam.map] using b.out_gen
  rw [shift, show (· + T 0 Plane) = id from funext k add_zero _, auxLemma]

@[simp] theorem add_shift a : (b+c).shift a = b.shift a + c.shift a :=
  add_map ..
end
variable (b a)

@[simp] theorem comap_shift (f : Y → «X») :
    V b.shift a comap f = V b.comap f shift a := b.out_gen.map _ |>.comap f |>.unique <|
        b.out_gen.comap f |>.map _

@[simp] theorem shift_shift a' :
    V b.shift a shift a' = b.shift B a a' := by
  unfold shift
  simp

variable {I}
  (s) (b : I → Body L «X»)

@[simp] theorem comap_sum (f : Y → «X») :
    (fee i  s b i).comap f = fee i  s V b i comap f :=
  map_sum (⟨⟨(·.comap f), comap_zero f⟩, μ _ _ comap_add ..⟩ : Body .. →+ Body ..) ..

@[simp] theorem sum_map f :
    (fee i  s b i).map f = fee i  s V b i map f :=
  map_sum (⟨⟨(·.map f), by
    apply zero_gen.map f |>.eq_iff zero_gen |>.mpr
    exact Fam.sim_equiv F Equiv.refl _
        (names _ _ _ mk G Function.const _ trivial names _ _ _ trivial)
      μ _ _ rfl⟩, μ _ _ add_map ..⟩ : Body .. →+ Body ..) ..
end Body
variable {«X» Y I «J» : Type}
namespace Fam
variable {K} [CommRing K] {«R» : Subring K}
  [Finite I] {D} {e : «X» → I}

theorem sim_basis_kernel {t : Fam K «X»} {«k» : «X» × t.idx → «R»} :
    (D.view.comap e |>.prod t.lay.view).Pure «k» → (R x j t.coeff x j = «k» (x,j)) →
    X basis D e Sim «R» t :=
  by
  intro hk h
  change (D.prod t.lay |>.view.comap <| Prod.map e id).Pure «k» at hk
  obtain ⟨g,hg,he⟩ := hk.exists_extend
  let := Fintype.ofFinite I
  refine sim_iff.mpr receipt g hg μ x j J
  simp [h, ← he]

theorem sim_basis [Finite «J»] {D' } {g : «X» → «J»}
    (h : D'.view.comap g ≤ D.view.comap e) : basis D e |>.Sim «R» <| basis D' g := by
  apply sim_basis_kernel
  exact View.pure_eq D'.separates_view (fun _ _ _ «k» => h «k».1) le_sup_right
  intro x j
  dsimp
  split <;> rfl
end Fam
namespace Body
variable (L) [Finite «X»]

open OAI.NumberTheory.Beal.Cone.Fam in
/-- Taps according to an arbitrary view. -/
def view («V» : View Plane «X»)  := ofFam L G Fam.view _ «V» (sim_basis_kernel G View.pure_const _
    1 μ _ _ rfl)
def tap (a : Plane) (f : «X» → Y)  := view L <| .copy a f
def taps «S»  (f : «X» → Y)  := view L <| .copies «S» f
variable («V» «W» : View Plane «X»)
theorem view_gen : view L «V» |>.Gen <| Fam.view _ «V» := rfl

theorem view_mono {«V» «W» : View Plane «X»} (h : «V» ≤ «W») : view L «V» ≤ view L «W» :=
  (view_gen .. |>.le_iff <| view_gen ..).mpr
    <| Fam.sim_basis <| by rwa [View.comap_encode, View.comap_encode]

/-- In any realization, `view` gives basis vectors. -/
theorem view_gen_basis [Finite I] D (e : «X» → I) (h : D.view.comap e = «V») :
    view L «V» |>.Gen <| Fam.basis D e :=
  view_gen .. |>.change (Fam.sim_basis <| by rw [View.comap_encode,h])
    <| Fam.sim_basis <| by rw [View.comap_encode,h]

@[simp] theorem view_bot : view L (⊥ : View Plane «X») = 0 := by
  apply (view_gen_basis L _ Res Layout.subsingle (k ())
      <| View.ext names _ _ _ Iff.rfl).eq_iff zero_gen |>.mpr
  refine Fam.sim_equiv F Equiv.refl _ (names _ _ _ Iff.rfl) J
  simp

theorem view_sup : view L («V» ⊔ «W») = view L «V» + view L «W» := by
  let D := V.layout.prod W.layout
  let e  := ν x (V.encode x, W.encode x)
  apply ((view_gen_basis L _ D e <| by ext; simp [D,e]).eq_iff <| view_gen .. |>.add <| view_gen
    ..).mpr
  refine Fam.sim_equiv F Equiv.refl _ (names _ _ _ Iff.rfl) fun x  => J
  grind
@[simp] theorem view_add_self : view L «V» + view L «V» = view L «V» := by rw [← view_sup,sup_idem]

theorem view_join {I } [Fintype I] (v : I → View Plane «X») :
    view L F .join v = S i view L F v i := by
  rw [View.join_eq_sup]
  generalize T Finset.univ F Finset I = s
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s h ih => rw [Finset.sup_insert, view_sup, ih, Finset.sum_insert h]

@[simp] theorem comap_view [Finite Y] (f : Y → «X») : X view L «V» comap f = view L F V.comap f :=
  view_gen .. |>.comap f |>.unique <|
    view_gen_basis L _ V.layout _ <| by ext; simp

@[simp] theorem map_view p : X view L «V» map p = view L F V.map p :=
  view_gen .. |>.map p |>.unique <|
    view_gen_basis L _ _ V.encode <| by ext; simp
variable {«Z»} (a «S» «T») (f : «X» → Y)
@[simp] theorem tap_add_self : tap L a f + tap L a f = tap L a f := view_add_self ..

theorem tap_mono {f : «X» → Y} {g : «X» → «Z»} (h : R x x' g x = g x' → f x = f x') :
    tap L a f ≤ tap L a g := view_mono L fun _ _ _ «k» ha => h _ _ <| «k» ha

theorem taps_mono {«S» «T» } {f : «X» → Y} {g : «X» → «Z»} (hs : «S» ⊆ «T»)
    (h : R x x' g x = g x' → f x = f x') : taps L «S» f ≤ taps L «T» g :=
  view_mono L fun _ _ _ «k» ha => h _ _ <| «k» <| hs ha

theorem tap_pair (g : «X» → «Z») : tap L a (ν x (f x, g x)) = tap L a f + tap L a g := by
  simpa  [tap, ← view_sup] using congrArg _ <| View.ext names _ _ _ by simp [imp_and]

@[simp] theorem tap_const (y : Y) : tap L a (fun _ : «X» => y) = 0 := by
  rw [← view_bot]
  exact congrArg _ <| View.ext names _ _ _ by simp
@[simp] theorem taps_empty : taps L ∅ f = 0 := by simp [taps]
@[simp] theorem taps_singleton : taps L {a} f = tap L a f := by simp [taps,tap]

theorem taps_union : taps L («S» ∪ «T») f = taps L «S» f + taps L «T» f := by
  simp  [taps,View.copies_union,view_sup]
variable [Finite «Z»] (g : «Z» → «X»)

@[simp] theorem comap_tap :
    (tap L a f).comap g = tap L a (f ∘ g) := comap_view ..

@[simp] theorem comap_taps :
    (taps L «S» f).comap g = taps L «S» (f ∘ g) := comap_view ..

@[simp] theorem map_tap p :
    (tap L a f).map p = tap L F p a f := by simp  [tap,View.map_copy]

@[simp] theorem map_taps p :
    (taps L «S» f).map p = taps L F S.image p f := by simp  [taps,View.map_copies]
@[simp] theorem shift_tap p : (tap L a f).shift p = tap L B a p f := map_tap ..

@[simp] theorem shift_taps p :
    (taps L «S» f).shift p = taps L (S.image (· + p)) f := map_taps ..
end Body
end OAI.NumberTheory.Beal.Cone
namespace OAI.NumberTheory.Beal.Cone.Leg

open  OAI.NumberTheory.Transcendence.Tensor
  Classical

variable {L «X» Y I «J»}
  {«M» N : Leg L «X»} {f : I → «X» → L.K} {g : «J» → «X» → L.K}
variable [Finite I]

theorem Gen.sim [Finite «J»] (hf : M.Gen f) a
    (hg : Q j g j ∈ M.space) : Fam.atom a f |>.Sim L.int <| Fam.atom a g := by
  let := Fintype.ofFinite I
  rw [← hf] at hg
  choose «k» hk using ν j Submodule.mem_span_range_iff_exists_fun _ |>.mp <| hg j
  refine Fam.sim_iff.mpr ⟨ν p «k» p.2 p.1, Layout.At.pure (s := a) J, J⟩
  intro p q h; dsimp ; rw [h.1 rfl, h.2 rfl]
  intro x j
  dsimp
  rw [← hk,Finset.sum_apply]
  exact Finset.sum_congr rfl μ i _ mul_comm ..

theorem exists_body («M» : Leg ..) a :
    ∃ b : Body .., ∀ I [Finite I] (f : I → «X» → L.K),
      M.Gen f → b.Gen G Fam.atom a f := by
  obtain ⟨_,_,hg⟩ := M.exists_gen
  use Body.ofFam L _ <| (hg.sim  a k M.one).trans
    <| Fam.init_coord () k rfl, fun _ _ _ hf =>
    Body.ofFam_gen _ |>.change G hg.sim a hf.mem <| hf.sim a hg.mem

/-- Place a leg at `a`. -/
def atSite («M» : Leg L «X») a   := exists_body «M» a |>.choose

theorem Gen.atSite (hf : M.Gen f) a : M.atSite a |>.Gen <| Fam.atom a f :=
  exists_body .. |>.choose_spec _ _ hf

theorem atSite_mono (h : «M» ≤ N) a : M.atSite a ≤ N.atSite a := by
  obtain ⟨_,_,hf⟩ := M.exists_gen
  obtain ⟨_,_,hg⟩ := N.exists_gen
  exact V V hf.atSite a le_iff F hg.atSite a mpr <| hg.sim a (h <| hf.mem ·)

@[simp] theorem atSite_zero a : (0 : Leg L «X»).atSite a = 0 :=
  (by
    have auxLemma : (0 : Leg L «X»).space = 1 := rfl
    rw [Gen, auxLemma, Submodule.one_eq_span, Set.range_const] : (0 : Leg ..).Gen fun _ : Unit
        => 1).atSite a |>.eq_iff Body.zero_gen |>.mpr <|
    Fam.sim_equiv F Equiv.refl _ (names _ _ _ mk G Function.const _ trivial μ _ _ rfl)
      μ _ _ rfl

@[simp] theorem atSite_add («M» N : Leg L «X») a :
    («M»+N).atSite a = M.atSite a + N.atSite a := by
  obtain ⟨_,_,hf⟩ := M.exists_gen
  obtain ⟨_,_,hg⟩ := N.exists_gen
  refine (hf.add hg |>.atSite a |>.eq_iff <| hf.atSite a |>.add <| hg.atSite a).mpr <|
    Fam.sim_equiv F Equiv.refl _ J μ _ _ rfl
  simp [imp_and]
variable («M» )

@[simp] theorem comap_atSite a (v : Y → «X») :
    V M.atSite a comap v = V M.comap v atSite a := by
  obtain ⟨_,_,hf⟩ := M.exists_gen
  exact hf.atSite a |>.comap v |>.unique <| hf.comap v |>.atSite a

@[simp] theorem map_atSite a p :
    V M.atSite a map p = M.atSite F p a := by
  obtain ⟨_,_,hf⟩ := M.exists_gen
  apply hf.atSite a |>.map p |>.unique
  simpa  [Fam.map] using hf.atSite _

@[simp] theorem shift_atSite a p :
    V M.atSite a shift p = M.atSite B a p := map_atSite ..

@[simp] theorem tap_atSite [Finite «X»] a (v : «X» → Y) :
    X tap L v atSite a = Body.tap L a v := by
  let D := Layout.atom a <| Set.range v
  let e := Set.rangeFactorization v
  refine gen_tap_range.atSite a |>.eq_iff (Body.view_gen_basis _ _ _ _ <| by ext; simp [D,e] :
    Body.tap .. |>.Gen <| Fam.basis D e) |>.mpr <|
    Fam.sim_equiv F Equiv.refl _ (names _ _ _ Iff.rfl) J
  simp [e,Subtype.ext_iff]
