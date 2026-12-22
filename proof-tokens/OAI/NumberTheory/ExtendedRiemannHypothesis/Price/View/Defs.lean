-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Transcendence.Tensor.Layout.Restrictions
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
/-- A system of site-local views, specified by the equivalence relation
of having the same local data. -/
structure View (S X : Type) where
  /-- At each site, agreement of the available information. -/
  rel : S → X → X → Prop
  equivalence s : Equivalence <| rel s
  fin : Set.Finite {s | ∃ x y, ¬ rel s x y}

namespace View
variable {S S' X Y : Type} {A : Type*}
@[ext]
theorem ext {V W : View S X} (h : ∀ s x y, V.rel s x y ↔ W.rel s x y) : V = W := by
  cases V; congr; funext; exact propext <| h ..

/-- Sites with some information. -/
def supp (V : View S X)  := {s | ∃ x y, ¬ V.rel s x y}
theorem finite_supp (V : View S X) : V.supp.Finite := V.fin
theorem rel_of_notMem (V : View ..) {s : S} (h : s ∉ V.supp) (x y : X) : V.rel s x y :=
  Classical.byContradiction fun hn => h ⟨x, y, hn⟩

@[refl, simp]
theorem refl (V : View ..) (s : S) (x : X) : V.rel s x x := (V.equivalence s).refl x

@[symm]
theorem symm (V : View ..) {s : S} {x y : X} (h : V.rel s x y) : V.rel s y x :=
  (V.equivalence s).symm h
theorem trans (V : View ..) {s : S} {x y z : X}
    (h : V.rel s x y) (k : V.rel s y z) : V.rel s x z := (V.equivalence s).trans h k

/-- The value is available at `s`: a function of the local data. -/
def Has (V : View S X) (s : S) (f : X → A)  := ∀ ⦃x y⦄, V.rel s x y → f x = f y

/-- Knowing the views at all sites recovers the original data. -/
def Separates (V : View S X)  := ∀ ⦃x y⦄, (∀ s, V.rel s x y) → x = y

/-- Weak to strong information order. -/
instance : PartialOrder <| View S X where
  le V W := ∀ ⦃s x y⦄, W.rel s x y → V.rel s x y
  le_refl _ _ _ _ := id
  le_trans _ _ _ h k _ _ _ l := h <| k l
  le_antisymm _ _ h k := ext fun _ _ _ => ⟨fun l => k l, fun l => h l⟩

/-- Bottom: no information. -/
instance : OrderBot <| View S X where
  bot :=
    ⟨_,
    fun _ => ⟨fun _ => ⟨⟩, fun _ => ⟨⟩, fun _ _ => ⟨⟩⟩,
    by simp⟩
  bot_le _ _ _ _ _ := trivial

@[simp] theorem rel_bot s x y : (⊥ : View S X).rel s x y := trivial
instance : Inhabited <| View S X := ⟨⊥⟩

/-- Supremum: combined information. -/
instance : SemilatticeSup <| View S X where
  sup V W :=
    ⟨_,
    fun _ =>
        ⟨fun x => ⟨V.refl .., W.refl ..⟩,
        fun h => ⟨V.symm h.1, W.symm h.2⟩,
        fun h k => ⟨V.trans h.1 k.1, W.trans h.2 k.2⟩⟩,
    (V.fin.union W.fin).subset fun _ ⟨x,y,h⟩ =>
        (not_and_or.mp h).imp (fun k => ⟨x,y,k⟩) fun k => ⟨x,y,k⟩⟩
  le_sup_left _ _ _ _ _ := And.left
  le_sup_right _ _ _ _ _ := And.right
  sup_le _ _ _ h k _ _ _ l := ⟨h l, k l⟩

@[simp] theorem rel_sup (V W : View ..) (s : S) (x y : X) :
    (V ⊔ W).rel s x y ↔ V.rel s x y ∧ W.rel s x y := Iff.rfl

/-- Supremum over a finite type. The local relation reduces definitionally
to `∀ i, ...`. -/
def join {I } [Finite I] (V : I → View S X) : View S X where
  rel s x y := ∀ i, (V i).rel s x y
  equivalence _ :=
    ⟨fun _ i => (V i).refl ..,
     fun h i => (V i).symm <| h i,
     fun h k i => (V i).trans (h i) <| k i⟩
  fin := (Set.finite_iUnion fun i => (V i).fin).subset <| by
    rintro s ⟨x, y, h⟩
    obtain ⟨i, hi⟩ := not_forall.mp h
    exact Set.mem_iUnion.mpr ⟨i, x, y, hi⟩

@[simp] theorem rel_join {I } [Finite I] (V : I → View ..) (s : S) (x y : X) :
    (join V).rel s x y ↔ ∀ i, (V i).rel s x y := Iff.rfl

/-- Share one signal over a finite set of sites. -/
def signal {s : Set S} (h : s.Finite) (f : X → A) : View S X where
  rel t x y := t ∈ s → f x = f y
  equivalence _ := ⟨fun _ _ => rfl, fun h e => (h e).symm, fun h k e => (h e).trans <| k e⟩
  fin := h.subset fun _ ⟨_,_,k⟩ => (Classical.not_imp.mp k).1

def copy (s : S) (f : X → A)  := signal (Set.finite_singleton s) f
def copies (s : Finset S) (f : X → A)  := signal s.finite_toSet f
@[simp] theorem rel_copy s (f : X → A) (t : S) x y :
    (copy s f).rel t x y ↔ t = s → f x = f y := Iff.rfl
@[simp] theorem rel_copies s (f : X → A) (t : S) x y :
    (copies s f).rel t x y ↔ t ∈ s → f x = f y := Iff.rfl

/-- Relabel the data via a function. -/
def comap (V : View S X) (f : Y → X) : View S Y where
  rel s x y := V.rel s (f x) _
  equivalence _ := .mk (fun _ => V.refl ..) V.symm V.trans
  fin := V.fin.subset fun _ ⟨_, _, h⟩ => ⟨_, _, h⟩

@[simp] theorem rel_comap (V : View ..) (f : Y → X) (s : S) x y :
    (V.comap f).rel s x y ↔ V.rel s (f x) (f y) := Iff.rfl

/-- Rename/merge sites. -/
def map (V : View S X) (f : S → S') : View S' X where
  rel t x y := ∀ s, f s = t → V.rel s x y
  equivalence _ :=
    ⟨fun _ _ _ => V.refl .., fun h s e => V.symm <| h s e,
     fun h k s e => V.trans (h s e) <| k s e⟩
  fin := (V.fin.image f).subset <| by
    rintro t ⟨x, y, h⟩
    simp at h
    obtain ⟨s,e,n⟩ := h
    use s, ⟨x, y, n⟩

@[simp] theorem rel_map (V : View ..) (f : S → S') t (x y : X) :
    (V.map f).rel t x y ↔ ∀ s, f s = t → V.rel s x y := Iff.rfl

/-- Product labels. -/
def prod (V : View S X) (W : View S Y)  := V.comap Prod.fst ⊔ W.comap Prod.snd

/-- A factor computable as a product of local factors. -/
def Pure (V : View S X) {K : Type} [CommMonoid K] (T : X → K)  :=
  ∃ (s : Finset S) (c : K) (f : S → X → K),
    (∀ i, V.Has i <| f i) ∧ ∀ x, T x = c * ∏ i ∈ s, f i x
end View
end OAI.NumberTheory.ExtendedRiemannHypothesis

namespace OAI.NumberTheory.Transcendence.Tensor.Layout
variable {S X : Type}
/-- Every finite layout gives a view. -/
def view [Finite X] (L : Layout S X) : OAI.NumberTheory.ExtendedRiemannHypothesis.View S X := .mk
  L.rel L.equivalence L.finite_supp

@[simp] theorem rel_view [Finite X] (L : Layout ..) (s : S) (x y : X) :
    L.view.rel s x y ↔ L.rel s x y := Iff.rfl
end OAI.NumberTheory.Transcendence.Tensor.Layout
