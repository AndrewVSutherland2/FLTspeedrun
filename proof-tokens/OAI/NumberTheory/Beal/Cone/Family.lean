-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.Cone.Geometry
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.View.Expansion
noncomputable section
namespace OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped Classical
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
section
variable (t : Fam K «X»)
/-- Pull back in assignments. -/
abbrev comap (f : Y → «X») : Fam K Y := .«mk» t.idx t.lay (t.coeff <| f ·)

/-- Change sites. -/
abbrev map (f : Plane → Plane) : Fam K «X» := .«mk» t.idx F t.lay.map f t.coeff

/-- Change coefficients. -/
abbrev mapCoeff (f : K → K') : Fam K' «X» := .«mk» t.idx t.lay μ x i f <| t.coeff x i
end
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
  simp only [e', e, a, b, Finset.sum_mul, AddSubmonoidClass.coe_finsetSum, Subring.coe_mul,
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
  simp only [Fam.tmul, Fintype.sum_prod_type, e, d, Finset.sum_mul_sum, Subring.coe_mul]
  grind

/-- The body is allowed to be dropped: can simulate the constant 1. -/
def Init («R» : Subring K) (t : Fam K «X»)  := t.Sim «R» <| unit ..
theorem init_unit : unit K «X» |>.Init «R» := sim_refl _
theorem init_coord i (h : Q x t.coeff x i = 1) : t.Init «R» :=
  sim_pull _ (fun _ _ _ _ => t.lay.refl ..) μ x _ h x |>.symm
section
variable (h : t.Init «R»)
include h
theorem Init.tmul («k» : u.Init «R») : t.tmul «u» |>.Init «R» :=
  Sim.tmul h «k» |>.trans <| init_coord ((),()) k mul_one _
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
