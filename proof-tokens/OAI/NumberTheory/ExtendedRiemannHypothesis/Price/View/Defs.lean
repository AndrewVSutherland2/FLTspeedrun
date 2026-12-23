-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Transcendence.Tensor.Layout.Restrictions
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
/-- A system of site-local views, specified by the equivalence relation
of having the same local data. -/
structure View («S» «X» : Type) where
  /-- At each site, agreement of the available information. -/
  rel : «S» → «X» → «X» → Prop
  equivalence s : Equivalence <| rel s
  fin : Set.Finite {s | ∃ x y, ¬ rel s x y}

namespace View
variable {«S» S' «X» Y} {A : Type*}
@[ext]
theorem ext {«V» «W» : View «S» «X»} (h : ∀ s x y, V.rel s x y ↔ W.rel s x y) : «V» = «W» := by
  cases «V»; congr; funext; exact propext <| h ..

section
variable («V» : View «S» «X»)
/-- Sites with some information. -/
def supp := {s | ∃ x y, ¬ V.rel s x y}
theorem finite_supp : V.supp.Finite := V.fin
end
section
variable («V» : View ..) {s : «S»}
theorem rel_of_notMem (h : s ∉ V.supp) (x y : «X») : V.rel s x y :=
  Classical.byContradiction (h ⟨x, y, ·⟩)

@[refl, simp]
theorem refl («V» : View ..) (s : «S») (x : «X») : V.rel s x x := V.equivalence s |>.refl x

@[symm]
theorem symm {x y : «X»} (h : V.rel s x y) : V.rel s y x :=
  V.equivalence s |>.symm h
theorem trans {x y z : «X»} : V.rel s x y → V.rel s y z → V.rel s x z :=
  V.equivalence s |>.trans
end

section
variable («V» : View «S» «X»)
/-- The value is available at `s`: a function of the local data. -/
def Has (s : «S») (f : «X» → A)  := ∀ ⦃x y⦄, V.rel s x y → f x = f y

/-- Knowing the views at all sites recovers the original data. -/
def Separates := ∀ ⦃x y⦄, (Q s V.rel s x y) → x = y
end

/-- Weak to strong information order. -/
instance : PartialOrder <| View «S» «X» where
  le «V» «W» := ∀ ⦃s x y⦄, W.rel s x y → V.rel s x y
  le_refl _ _ _ _ := id
  le_trans _ _ _ h «k» _ _ _ l := h <| «k» l
  le_antisymm _ _ h «k» := ext names _ _ _ ⟨(«k» ·), (h ·)⟩

/-- Bottom: no information. -/
instance : OrderBot <| View «S» «X» where
  bot :=
    ⟨_,
    k ⟨k ⟨⟩, k ⟨⟩, μ _ _ ⟨⟩⟩,
    by simp⟩
  bot_le _ _ _ _ _ := trivial

@[simp] theorem rel_bot s x y : (⊥ : View «S» «X»).rel s x y := trivial

/-- Supremum: combined information. -/
instance : SemilatticeSup <| View «S» «X» where
  sup «V» «W» :=
    ⟨_,
    k ⟨ν x mk Res V.refl W.refl ..,
        ν h mk F V.symm h.1 W.symm h.2,
        μ h «k» mk G V.trans h.1 «k».1 W.trans h.2 «k».2⟩,
    V.fin.union W.fin |>.subset fun _ receipt x y h =>
        not_and_or.mp h |>.imp (⟨x,y,·⟩) (⟨x,y,·⟩)⟩
  le_sup_left _ _ _ _ _ := And.left
  le_sup_right _ _ _ _ _ := And.right
  sup_le _ _ _ h «k» _ _ _ l := mk F h l «k» l

@[simp] theorem rel_sup («V» «W» : View ..) (s : «S») (x y : «X») :
    («V» ⊔ «W»).rel s x y ↔ V.rel s x y ∧ W.rel s x y := Iff.rfl

/-- Supremum over a finite type. The local relation reduces definitionally
to `∀ i, ...`. -/
def join {I } [Finite I] («V» : I → View «S» «X») : View «S» «X» where
  rel s x y := Q i «V» i |>.rel s x y
  equivalence _ :=
    ⟨μ _ i «V» i |>.refl ..,
     μ h i «V» i |>.symm <| h i,
     names h «k» i «V» i |>.trans F h i <| «k» i⟩
  fin := Set.finite_iUnion («V» · |>.fin) |>.subset <| by
    rintro s ⟨x, y, h⟩
    obtain ⟨i, hi⟩ := not_forall.mp h
    exact Set.mem_iUnion.mpr ⟨i, x, y, hi⟩

@[simp] theorem rel_join {I } [Finite I] («V» : I → View ..) (s : «S») (x y : «X») :
    V join «V» rel s x y ↔ Q i «V» i |>.rel s x y := Iff.rfl

/-- Share one signal over a finite set of sites. -/
def signal {s : Set «S»} (h : s.Finite) (f : «X» → A) : View «S» «X» where
  rel t x y := t ∈ s → f x = f y
  equivalence _ := ⟨μ _ _ rfl, μ h e h e |>.symm, names h «k» e h e |>.trans <| «k» e⟩
  fin := h.subset fun _ receipt _ _ «k» => Classical.not_imp.mp «k» |>.1

def copy (s : «S») (f : «X» → A)  := signal F Set.finite_singleton s f
def copies (s : Finset «S») (f : «X» → A)  := signal s.finite_toSet f
section
variable (s) (f : «X» → A) (t : «S»)
@[simp] theorem rel_copy x y :
    X copy s f rel t x y ↔ t = s → f x = f y := Iff.rfl
@[simp] theorem rel_copies x y :
    X copies s f rel t x y ↔ t ∈ s → f x = f y := Iff.rfl
end

/-- Relabel the data via a function. -/
def comap («V» : View «S» «X») (f : Y → «X») : View «S» Y where
  rel s x y := V.rel s F f x _
  equivalence _ := .«mk» (k V.refl ..) V.symm V.trans
  fin := V.fin.subset fun _ receipt _ _ h => receipt _ _ h

section
variable («V» : View ..)
@[simp] theorem rel_comap (f : Y → «X») (s : «S») x y :
    V V.comap f rel s x y ↔ V.rel s F f x F f y := Iff.rfl

/-- Rename/merge sites. -/
def map («V» : View «S» «X») (f : «S» → S') : View S' «X» where
  rel t x y := Q s f s = t → V.rel s x y
  equivalence _ :=
    ⟨names _ _ _ V.refl .., names h s e V.symm <| h s e,
     fun h «k» s e => V.trans G h s e <| «k» s e⟩
  fin := V.fin.image f |>.subset <| by
    rintro t ⟨x, y, h⟩
    simp at h
    obtain ⟨s,e,n⟩ := h
    use s, receipt x y n

@[simp] theorem rel_map (f : «S» → S') t (x y : «X») :
    V V.map f rel t x y ↔ Q s f s = t → V.rel s x y := Iff.rfl
end

variable («V» : View «S» «X»)
/-- Product labels. -/
def prod («W» : View «S» Y)  := V.comap Prod.fst ⊔ W.comap Prod.snd

/-- A factor computable as a product of local factors. -/
def Pure {K : Type} [CommMonoid K] («T» : «X» → K)  :=
  ∃ (s : Finset «S») (c : K) (f : «S» → «X» → K),
    (Q i V.Has i <| f i) ∧ Q x «T» x = c * ∏ i ∈ s, f i x
end View
end OAI.NumberTheory.ExtendedRiemannHypothesis

namespace OAI.NumberTheory.Transcendence.Tensor.Layout
variable {«S» «X»}
variable [Finite «X»]
/-- Every finite layout gives a view. -/
def view (L : Layout «S» «X») : OAI.NumberTheory.ExtendedRiemannHypothesis.View «S» «X» := .«mk»
  L.rel L.equivalence L.finite_supp

@[simp] theorem rel_view (L : Layout ..) (s : «S») (x y : «X») :
    L.view.rel s x y ↔ L.rel s x y := Iff.rfl
