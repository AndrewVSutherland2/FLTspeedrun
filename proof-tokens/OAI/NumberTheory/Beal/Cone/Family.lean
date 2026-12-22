-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.Cone.Geometry
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.View.Expansion
noncomputable section
namespace OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped Classical
/-- A family of placed tensors, indexed by assignments `X`,
sharing a single layout. -/
structure Fam (K X : Type) where
  idx : Type
  [finite : Finite idx]
  lay : Layout Plane idx
  coeff : X → idx → K
attribute [instance] Fam.finite
namespace Fam
variable {K K' X Y I : Type}
/-- Pull back in assignments. -/
abbrev comap (t : Fam K X) (f : Y → X) : Fam K Y := .mk t.idx t.lay fun y => t.coeff <| f y

/-- Change sites. -/
abbrev map (t : Fam K X) (f : Plane → Plane) : Fam K X := .mk t.idx (t.lay.map f) t.coeff

/-- Change coefficients. -/
abbrev mapCoeff (t : Fam K X) (f : K → K') : Fam K' X := .mk t.idx t.lay fun x i => f <| t.coeff x i
abbrev unit K X [One K] : Fam K X := ⟨Unit, .subsingle .., fun _ _ => 1⟩

/-- Place a list of observations, indexed by `I`, at a single site. -/
abbrev atom [Finite I] (a : Plane) (f : I → X → K) : Fam K X := ⟨I, .atom a I, fun x i => f i x⟩
abbrev basis [Zero K] [One K] [Finite I] (D : Layout Plane I) (e : X → I) : Fam K X :=
  .mk I D fun x i => if e x = i then 1 else 0

/-- Place taps as specified by a view. -/
abbrev view K [Zero K] [One K] [Finite X] (V : View Plane X) : Fam K X :=
  basis V.layout V.encode

/-- Juxtapose two families, sharing assignments. -/
abbrev tmul [Mul K] (t u : Fam K X) : Fam K X :=
  ⟨_, t.lay.prod u.lay, fun x p => t.coeff x p.1 * u.coeff x p.2⟩
abbrev tpi [Fintype I] [CommMonoid K] (t : I → Fam K X) : Fam K X :=
  ⟨_, Layout.pi fun i => (t i).lay, fun x p => ∏ i, (t i).coeff x (p i)⟩

/-- The total, intended for finite `X`. -/
def total [AddCommMonoid K] (t : Fam K X) : t.idx → K := fun i => ∑ᶠ x, t.coeff x i
theorem total_apply [AddCommMonoid K] [Fintype X] (t : Fam K X) i :
    t.total i = ∑ x, t.coeff x i := finsum_eq_sum_of_fintype _

variable [CommRing K] {R : Subring K} {t u v : Fam K X}
/-- Simultaneous local simulation over `R`. -/
def Sim (R : Subring K) (t u : Fam K X)  :=
  ∃ f : t.idx × u.idx → R, (t.lay.prod u.lay).Pure f ∧
    ∀ x j, u.coeff x j = ∑ᶠ i, t.coeff x i * f (i,j)

theorem sim_iff [Fintype t.idx] :
    t.Sim R u ↔ ∃ f : t.idx × u.idx → R, (t.lay.prod u.lay).Pure f ∧
      ∀ x j, u.coeff x j = ∑ i, t.coeff x i * f (i,j) := by
  simp only [Sim, finsum_eq_sum_of_fintype]

theorem Sim.trans (h : t.Sim R u) (k : u.Sim R v) : t.Sim R v := by
  let := Fintype.ofFinite t.idx
  let := Fintype.ofFinite u.idx
  rw [sim_iff] at h k ⊢
  obtain ⟨f, hf, e⟩ := h
  obtain ⟨g, hg, e'⟩ := k
  let a (p : (t.idx × v.idx) × u.idx) := (p.1.1, p.2)
  let b (p : (t.idx × v.idx) × u.idx) := (p.2, p.1.2)
  refine ⟨_, ((hf.pull (fun _ _ _ h => ⟨h.1.1, h.2⟩ : ((t.lay.prod v.lay).prod u.lay).Local
    (t.lay.prod u.lay) a)).mul <| hg.pull (fun _ _ _ h => ⟨h.2, h.1.2⟩ : ((t.lay.prod v.lay).prod
      u.lay).Local (u.lay.prod v.lay) b)).contract, fun x j => ?_⟩
  simp only [e', e, a, b, Finset.sum_mul, AddSubmonoidClass.coe_finsetSum, Subring.coe_mul,
    Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

theorem sim_pull e (hl : u.lay.Local t.lay e)
    (hc : ∀ x j, u.coeff x j = t.coeff x (e j)) : t.Sim R u := by
  let := Fintype.ofFinite t.idx
  refine sim_iff.mpr ⟨_, Layout.pure_eq (t.lay.local_fst u.lay)
    <| hl.comp <| t.lay.local_snd u.lay, fun x j => ?_⟩
  simp [hc, apply_ite _]

@[refl] theorem sim_refl (t : Fam K X) : t.Sim R t :=
  sim_pull id (fun _ _ _ h => h) fun _ _ => rfl
theorem Sim.comap (h : t.Sim R u) (f : Y → X) : (t.comap f).Sim R <| u.comap f := by
  obtain ⟨k,hk,e⟩ := h
  use k, hk, fun y => e _

theorem Sim.map (h : t.Sim R u) f : (t.map f).Sim R <| u.map f := by
  obtain ⟨k,hk,e⟩ := h
  have hk' := hk.map f
  simp at hk'
  use k

theorem Sim.tmul {v w } (h : t.Sim R u) (k : v.Sim R w) : (t.tmul v).Sim R <| u.tmul w := by
  let := Fintype.ofFinite t.idx
  let := Fintype.ofFinite v.idx
  rw [sim_iff] at h k ⊢
  obtain ⟨f,hf,e⟩ := h
  obtain ⟨g,hg,d⟩ := k
  let D := (t.tmul v).lay.prod (u.tmul w).lay
  refine ⟨_, (hf.pull (fun _ _ _ h => ⟨h.1.1,h.2.1⟩ : D.Local (t.lay.prod u.lay) fun x =>
    (x.1.1,x.2.1))).mul <| hg.pull (fun _ _ _ h => ⟨h.1.2,h.2.2⟩ : D.Local (v.lay.prod w.lay) fun x
      => (x.1.2,x.2.2)), fun x j => ?_⟩
  simp only [Fam.tmul, Fintype.sum_prod_type, e, d, Finset.sum_mul_sum, Subring.coe_mul]
  grind

/-- The body is allowed to be dropped: can simulate the constant 1. -/
def Init (R : Subring K) (t : Fam K X)  := t.Sim R <| unit ..
theorem init_unit : (unit K X).Init R := sim_refl _
theorem init_coord i (h : ∀ x, t.coeff x i = 1) : t.Init R :=
  sim_pull _ (fun _ _ _ _ => t.lay.refl ..) fun x _ => (h x).symm
theorem Init.tmul (h : t.Init R) (k : u.Init R) : (t.tmul u).Init R :=
  (Sim.tmul h k).trans <| init_coord ((),()) fun _ => mul_one _
theorem Init.comap (h : t.Init R) (f : Y → X) : (t.comap f).Init R := Sim.comap h f
theorem Init.map (h : t.Init R) f : (t.map f).Init R :=
  (Sim.map h f).trans <| init_coord () fun _ => rfl

/-- Local reindexing gives simulation both ways. -/
theorem sim_equiv (e : t.idx ≃ u.idx) (hl : ∀ a i j, t.lay.rel a i j ↔ u.lay.rel a (e i) (e j))
    (hc : ∀ x i, t.coeff x i = u.coeff x (e i)) : t.Sim R u ∧ u.Sim R t := by
  use sim_pull e.symm ?_ ?_
  exact sim_pull e (fun _ _ _ => (hl ..).mp) hc
  intro 
  grind
  grind
end Fam
end OAI.NumberTheory.Beal.Cone
