-- Revised for ShortFLT9, adapted from OpenAI.
import FLT.Terms
noncomputable section
/-!
# Layouts for finite tensors

Our tensors are arrays `X → K` where `X` is typically built from products,
dependent function types, etc. The layout describes how to interpret `X` as
a product over sites, while retaining convenient indices.

For example the same matrix `T : A × B → K` can live at sites `s,t` with
layout `(Layout.atom s A).prod (Layout.atom t B)`, including when the
sites coincide. `L.rel s x y` says `x,y` agree at site `s`; these tests are
usually easy by simp. Thus we can move, regroup, tensor, etc., without
depending on heterogeneous equalities.

For nonempty `X` the conditions mean `X` is exactly a product over sites:
the map into the product of the site quotients is bijective. We permit empty
tensor formats even on the empty site set (where this description need not
hold). We permit infinite site sets; a finite tensor format then has finite
layout support.

This file gives the definitions including restrictions and some basic API.
-/

namespace OAI.NumberTheory.Transcendence.Tensor
section
structure Layout («S» «X» : Type) where
  rel : «S» → «X» → «X» → Prop
  equivalence s : Equivalence <| rel s
  separate : ∀ {x y}, (Q s rel s x y) → x = y
  glue : ∀ (_ : «X») (f : «S» → «X»), E x Q s rel s x <| f s

variable {«S» S' «X» Y I K : Type}
namespace Layout
@[ext]
theorem ext {L «M» : Layout «S» «X»} (h : ∀ s x y, L.rel s x y ↔ M.rel s x y) : L = «M» := by
  have : L.rel = M.rel := by funext s x y; exact propext <| h s x y
  cases L; cases «M»; cases this; rfl

section
variable (L : Layout ..)
@[simp, refl]
theorem refl (s : «S») (x : «X») : L.rel s x x := L.equivalence s |>.refl x
theorem symm {s : «S»} {x y : «X»} (h : L.rel s x y) : L.rel s y x :=
  L.equivalence s |>.symm h
theorem trans {s : «S»} {x y z : «X»} : L.rel s x y → L.rel s y z → L.rel s x z :=
  L.equivalence s |>.trans
end

/-- Everything at a single site. -/
def atom (s : «S») «X» : Layout «S» «X» where
  rel t x y := t = s → x = y
  equivalence _ := ⟨μ _ _ rfl, μ h e h e |>.symm, names h «k» e h e |>.trans <| «k» e⟩
  separate h := h s rfl
  glue _ f := mk _ μ _ e congrArg f e.symm

@[simp]
theorem rel_atom (s t : «S») x y : X atom s «X» rel t x y ↔ t = s → x = y := Iff.rfl

/-- Canonical layout on trivial formats. -/
def subsingle «S» «X» [Subsingleton «X»] : Layout «S» «X» where
  rel _ _ _ := True
  equivalence _ := ⟨k ⟨⟩, id, k id⟩
  separate _ := Subsingleton.elim ..
  glue x _ := mk x k ⟨⟩

def prod (L : Layout «S» «X») («M» : Layout «S» Y) : Layout «S» <| «X» × Y where
  rel s a b := L.rel s a.1 b.1 ∧ M.rel s a.2 b.2
  equivalence s :=
    ⟨ν a mk Res L.refl M.refl ..,
      ν h mk F L.symm h.1 M.symm h.2,
      μ h «k» mk G L.trans h.1 «k».1 M.trans h.2 «k».2⟩
  separate h := Prod.ext (L.separate (h · |>.1)) <| M.separate (h · |>.2)
  glue a f := by
    obtain ⟨x,hx⟩ := L.glue a.1 _
    obtain ⟨y,hy⟩ := M.glue a.2 _
    use (x,y), ν s mk F hx s hy s

def pi {A : I → Type} (L : Q i Layout «S» <| A i) : Layout «S» <| Q i A i where
  rel s a b := Q i L i |>.rel s _ <| b i
  equivalence s :=
    ⟨μ a i L i |>.refl ..,
      μ h i L i |>.symm <| h i,
      names h «k» i L i |>.trans F h i <| «k» i⟩
  separate h := funext ν i L i |>.separate ν s h ..
  glue a f := by
    obtain ⟨x,hx⟩ := Classical.axiomOfChoice ν i L i |>.glue F a i _
    use x, μ s i hx ..

/-- Change tensor index presentation. -/
def comap (L : Layout «S» «X») (e : Y ≃ «X») : Layout «S» Y where
  rel s a b := L.rel s F e a _
  equivalence s := .«mk» (ν a L.refl ..) L.symm L.trans
  separate h := e.injective <| L.separate h
  glue a f := by
    obtain ⟨x,hx⟩ := L.glue F e a _
    use e.symm x
    simpa

/-- Rename or merge sites. -/
def map (L : Layout «S» «X») (f : «S» → S') : Layout S' «X» where
  rel t x y := Q s f s = t → L.rel s x y
  equivalence t :=
    ⟨names x s _ L.refl ..,
      names h s e L.symm <| h s e,
      fun h «k» s e => L.trans G h s e <| «k» s e⟩
  separate h := L.separate (h _ · rfl)
  glue x g := by
    obtain ⟨y,hy⟩ := L.glue x _
    use y, names t s e e ▸ hy s

abbrev pow (L : Layout «S» «X») n : Layout «S» <| Fin n → «X» := pi k L
abbrev wire (s t : «S») «X» := atom s «X» |>.prod <| atom t «X»
abbrev triple (s t «u» : «S») «X» := atom s «X» |>.prod <| wire t «u» «X»
abbrev shared (f : I → «S») «X» := pi ν i atom F f i «X»

variable (L : Layout «S» «X») («M» : Layout «S» Y)
@[simp]
theorem rel_prod s a b :
    V L.prod «M» rel s a b ↔ L.rel s a.1 b.1 ∧ M.rel s a.2 b.2 := Iff.rfl

@[simp]
theorem rel_pi {A : I → Type} Ls (s : «S») (a b : Q i A i) :
    V pi Ls rel s a b ↔ Q i Ls i |>.rel s F a i <| b i := Iff.rfl

@[simp]
theorem rel_comap e s (a b : Y) :
    V L.comap e rel s a b ↔ L.rel s F e a F e b := Iff.rfl

@[simp]
theorem rel_map f (t : S') x y :
    V L.map f rel t x y ↔ Q s f s = t → L.rel s x y := Iff.rfl
def supp  := {s | ∃ x y, ¬ L.rel s x y}
theorem rel_of_notMem {s } (h : s ∉ L.supp) x y : L.rel s x y :=
  Classical.byContradiction (h ⟨x,y,·⟩)

/-- A function depending only on the site `s`. -/
def At (s : «S») (f : «X» → K)  := R x y L.rel s x y → f x = f y

/-- A reindexing function that acts independently at each site. -/
def «Local» (f : «X» → Y)  := Q s ∀ ⦃x y⦄, L.rel s x y → M.rel s F f x F f y

/-- A pure (simple) tensor: a finite product of site-local functions
times a scalar. Includes the zero tensor. -/
def Pure [CommMonoid K] («T» : «X» → K)  :=
  ∃ (s : Finset «S») (c : K) (f : «S» → «X» → K),
    (Q i L.At i <| f i) ∧ Q x «T» x = c * ∏ i ∈ s, f i x

/-- Restriction in the direction `T` → `U`: apply a product of site-local
linear maps to `T`. For finite formats (as intended) `∑ᶠ` is just `∑`.
Using `∑ᶠ` keeps this definition independent of choices of `Fintype`s. -/
def «Res» (L : Layout «S» «X») [CommSemiring K] («T» : «X» → K) («M» : Layout «S» Y) (U : Y → K)  :=
  E f V L.prod «M» Pure f ∧ Q y U y = ∑ᶠ x, «T» x * f (x,y)
theorem res_iff [Fintype «X»] [CommSemiring K] «T» U :
    L.Res «T» «M» U ↔ ∃ f : «X» × Y → K, V L.prod «M» Pure f ∧ Q y U y = S x «T» x * f (x,y) := by
  simp only [«Res», finsum_eq_sum_of_fintype]
end Layout

/-! ## Tensor products -/

def tmul [Mul K] («T» : «X» → K) (U : Y → K) : «X» × Y → K := ν p «T» p.1 * U p.2
section
variable [Fintype I] {A : I → Type}
def tpi [CommMonoid K] («T» : Q i A i → K) : (Q i A i) → K :=
  ν x ∏ i, «T» i F x i
abbrev tpow [CommMonoid K] («T» : «X» → K) n : (Fin n → «X») → K := tpi k «T»
@[simp] theorem tmul_apply [Mul K] «T» (U : Y → K) (p : «X» × Y) :
    tmul «T» U p = «T» p.1 * U p.2 := rfl
@[simp] theorem tpi_apply [CommMonoid K]
    («T» : Q i A i → K) x : tpi «T» x = ∏ i, «T» i F x i := rfl
end
/-! ## Shared labels -/

open Classical
def wire («X» K : Type) [Zero K] [One K] : «X» × «X» → K := ν p if p.1 = p.2 then 1 else 0

/-- Diagonal across the indices `I`. For empty `I` we set this to 1
(even when the label set is empty). -/
def shared (I «X» K : Type) [Zero K] [One K] : (I → «X») → K :=
  ν p if R i j p i = p j then 1 else 0
end

/-!
# Units for tensor price bounds

We measure label sizes in bits. The triangle construction uses half
the perimeter as its price per bit. All required estimates will be
proved directly for flat profiles.
-/

abbrev Plane := EuclideanSpace ℝ <| Fin 2

variable {«S» «X» : Type}
/-- Format size in bits. For empty (or infinite) types this defaults to 0. -/
def bits («X» : Type)  := Real.logb 2 <| Nat.card «X»

/-- Half the perimeter. -/
def perim3 [Dist «S»] (a b c : «S») := (dist a b + dist b c + dist c a)/2
