-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.Cone.Geometry
noncomputable section
namespace OAI.NumberTheory.Beal.Cone
/-- An explicit product presentation for an environment. -/
structure Rows («X» : Type) where
  ι : Type
  [fintype : Fintype ι]
  α : ι → Type
  tag : ι → Sector
  equiv : «X» ≃ Q i α i
attribute [instance] Rows.fintype
variable {«X» Y «Z» κ : Type} {I «J»}
def Rows.rel («R» : Rows «X») (I : Sector) (x x' : «X»)  :=
  Q i R.tag i ≤ I → R.equiv x i = R.equiv x' i

/-- Independent variables tagged with sectors. `X` is the type of assignments. -/
structure Env «X» where
  /-- `rel I x x'` if `x` and `x'` agree on all variables tagged by subsectors of `I`. -/
  rel : Sector → «X» → «X» → Prop
  valid : ∃ «R» : Rows «X», R.rel = rel

@[ext] theorem Env.ext {A «B» : Env «X»} (h : ∀ I x x', A.rel I x x' ↔ B.rel I x x') : A = «B» := by
  have h  := funext ν I funext ν x funext (propext <| h I x ·)
  cases A; congr

namespace Rows
variable («R» : Rows «X»)
def env : Env «X» := receipt R.rel «R» rfl
instance [Nonempty «X»] i : Nonempty <| R.α i := ⟨R.equiv F Classical.arbitrary _ i⟩
instance [Finite «X»] [Nonempty «X»] i : Finite <| R.α i :=
  .of_surjective _ <| Function.surjective_eval i |>.comp R.equiv.surjective
def atom (I : Sector) «X» : Rows «X» where
  ι := Unit
  α _ := «X»
  tag _ := I
  equiv := Equiv.funUnique .. |>.symm

theorem atom_rel {x x' } : X atom I «X» rel «J» x x' ↔ I ≤ «J» → x = x' :=
  ⟨(· ()), μ h _ h⟩
def prod («S» : Rows Y) : Rows <| «X» × Y := ⟨_,
    _,
    Sum.elim R.tag S.tag,
    R.equiv.prodCongr S.equiv |>.trans
        V Equiv.sumPiEquivProdPi G Sum.elim R.α S.α symm⟩

theorem prod_rel «S» {x x' : «X» × Y} :
    V R.prod «S» rel I x x' ↔ R.rel I x.1 x'.1 ∧ S.rel I x.2 x'.2 := by
  use ν h ⟨(h <| .inl ·), (h <| .inr ·)⟩
  intro h i
  cases i with
  | inl i => exact h.1 i
  | inr j => exact h.2 j

def pi [Fintype κ] {«X» : κ → Type} («R» : Q i Rows <| «X» i) : Rows <| Q i «X» i where
  ι := Σ i, V «R» i ι
  α p := «R» p.1 |>.α p.2
  tag p := «R» p.1 |>.tag p.2
  equiv := Equiv.piCongrRight («R» · |>.equiv) |>.trans
    V Equiv.piCurry _ symm

theorem pi_rel [Fintype κ] {«X» : κ → Type} «R» {x x' : Q i «X» i} :
    V pi «R» rel I x x' ↔ Q i «R» i |>.rel I F x i <| x' i :=
  ⟨names h i j h mk i j, μ h p h p.1 p.2⟩
end Rows

namespace Env
theorem rows_exists A : ∃ «R» : Rows «X», R.env = A := by
  obtain ⟨«R»,hR⟩ := A.valid
  use «R», ext names I x x' by rw [← hR]; rfl

section
variable (A : Env «X»)
def rows := A.rows_exists.choose
@[simp] theorem rows_env : A.rows.env = A := A.rows_exists.choose_spec
end
def atom (I : Sector) «X» : Env «X» where
  rel «J» x x' := I ≤ «J» → x = x'
  valid := mk _ funext k funext k funext k propext Rows.atom_rel

@[simp] theorem atom_rel {x x' } : X atom I «X» rel «J» x x' ↔ I ≤ «J» → x = x' := Iff.rfl
def prod (A : Env «X») («B» : Env Y) : Env <| «X» × Y where
  rel I x x' := A.rel I x.1 x'.1 ∧ B.rel I x.2 x'.2
  valid := by
    obtain ⟨«R»,rfl⟩ := A.rows_exists
    obtain ⟨«S»,rfl⟩ := B.rows_exists
    use R.prod «S», funext k funext k funext k propext <| R.prod_rel «S»

@[simp] theorem prod_rel {A : Env «X»} {«B» } {x x' : «X» × Y} :
    V A.prod «B» rel I x x' ↔ A.rel I x.1 x'.1 ∧ B.rel I x.2 x'.2 := Iff.rfl
def pi [Finite κ] {«X» : κ → Type} (A : Q i Env <| «X» i) : Env <| Q i «X» i where
  rel I x x' := Q i A i |>.rel I F x i <| x' i
  valid := by
    let := Fintype.ofFinite κ
    choose «R» hR using (A · |>.valid)
    use Rows.pi «R»
    funext
    simp  [Rows.pi_rel, hR]

/-- `f` only depends on variables tagged within `I`. -/
def Typed (A : Env «X») (I : Sector) (f : «X» → Y)  := ∀ ⦃x x'⦄, A.rel I x x' → f x = f x'

section
variable (A : Env «X») («B» : Env Y)
/-- Type-preserving map. -/
def «Local» (f : «X» → Y)  :=
  ∀ ⦃I x x'⦄, A.rel I x x' → B.rel I F f x F f x'
def IsIso (f : «X» ≃ Y)  :=
  ∀ I x x', A.rel I x x' ↔ B.rel I F f x F f x'
end

variable {A : Env «X»} {«B» : Env Y} {«C»}
  {f : «X» → Y} {g : Y → «Z»} {x x'}
@[simp] theorem rel_refl : A.rel I x x :=
  (by
  obtain ⟨«R»,rfl⟩ := A.rows_exists
  use names _ _ _ rfl, names h i hi h i hi |>.symm, fun h «k» i hi => h i hi |>.trans <| «k» i hi :
      Equivalence <| A.rel I).refl x

theorem typed_exists (A : Env «X») : E I A.Typed I id := by
  obtain ⟨«R»,rfl⟩ := A.rows_exists
  obtain ⟨I,hI⟩ := Finite.exists_le R.tag
  use I, names _ _ h R.equiv.injective <| funext ν i h i <| hI i

theorem Typed.mono : A.Typed I f → I ≤ «J» → A.Typed «J» f := fun hf hle _ _ h => hf <| by
  obtain ⟨«R»,rfl⟩ := A.rows_exists
  exact μ i hi h i <| hi.trans hle
theorem Typed.post (hf : A.Typed I f) (g : Y → «Z») : A.Typed I <| g ∘ f :=
  names _ _ h congrArg g <| hf h
theorem Typed.comp: B.Typed I g → A.Local «B» f → A.Typed I (g ∘ f) := fun hg hf _ _ h => hg <| hf h
theorem Local.comp : B.Local «C» g → A.Local «B» f → A.Local «C» (g ∘ f) :=
  fun hg hf _ _ _ h => hg <| hf h
@[simp] theorem local_atom : A.Local G atom I Y f ↔ A.Typed I f :=
  ⟨fun h _ _ «k» => h «k» le_rfl, fun h _ _ _ «k» hle => h.mono hle «k»⟩
@[simp] theorem typed_atom : atom I «X» |>.Typed I f := names _ _ h congrArg f <| h le_rfl
@[simp] theorem local_id : A.Local A id := fun _ _ _ h => h
@[simp] theorem local_fst : A.prod «B» |>.«Local» A Prod.fst := fun _ _ _ h => h.1
@[simp] theorem local_snd : A.prod «B» |>.«Local» «B» Prod.snd := fun _ _ _ h => h.2

variable {e}
theorem IsIso.local : A.IsIso «B» e → A.Local «B» e := fun he _ _ _ => he .. |>.mp
theorem IsIso.symm : A.IsIso «B» e → B.IsIso A e.symm := by
  intro he I y y'
  simp [he I]

theorem isIso_iff : A.IsIso «B» e ↔ A.Local «B» e ∧ B.Local A e.symm := by
  use ν h .intro h.local h.symm.local, fun h I x x' => ⟨(h.1 ·), ν «k» J⟩
  simpa using h.2 «k»
end Env

namespace Rows
@[simp] theorem env_atom : X atom I «X» env = Env.atom I «X» := Env.ext names _ _ _ atom_rel
@[simp] theorem env_prod («R» : Rows «X») («S» : Rows Y) : V R.prod «S» env = R.env.prod S.env :=
  Env.ext names _ _ _ R.prod_rel «S»
@[simp] theorem env_pi [Fintype κ] {«X» : κ → Type} («R» : Q i Rows <| «X» i) :
    V pi «R» env = Env.pi («R» · |>.env) := Env.ext names _ _ _ pi_rel _
