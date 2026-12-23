-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.ProbeCalculus.Decoupling
open scoped PointwiseFamily
noncomputable section
namespace OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Cone Filter
open scoped Classical
variable {ι : Type} {«u» : Ultrafilter ι} {L : Series «u»} {«X» Y : ι → Type}
variable {A}
variable {«C» : ι → Type} [ΣK i Finite «C»] [ΣK i Nonempty «C»]
variable {I}
namespace Saturation
variable {ι : Type} {Tag : Type 1}
inductive Address (Args : Tag → ι → Type)
  | root
  | fresh (r : ℕ) tag n (f : Q i (Fin n → ℕ) → Args tag i)
      (children : Fin n → Address Args)

abbrev Sample (Args : Tag → ι → Type) := Address Args → ℕ

variable {Args : Tag → ι → Type}
def Address.nonce : Address Args → ℕ
  | .root => 0
  | .fresh r .. => r

def Address.request : Address Args → Option (Σ tag, Q i Sample Args → Args tag i)
  | .root => none
  | .fresh _ tag _ f children => some mk tag μ i ω f i <| ω ∘ children

/-- Projection of the sample space onto one chart. -/
structure Projection (Args : Tag → ι → Type) («C» : ι → Type) where
  map : Q i Sample Args → «C» i
  surj : Q i Function.Surjective <| map i
  supp : Finset <| Address Args
  dep : ∀ i ⦃ω ω'⦄, Set.EqOn ω ω' supp → map i ω = map i ω'

variable {«C» : ι → Type} (p : Projection Args «C»)
/-- Coordinates request `(tag,x)` at some fresh address. -/
theorem Projection.exists_address tag (x : Q i «C» i → Args ..) :
    ∃ a ∉ p.supp, a.request = some mk tag μ i ω x i <| p.map i ω := by
  obtain ⟨r,hr⟩ := Infinite.exists_notMem_finset <| p.supp.image Address.nonce
  let e  := Fintype.equivFin p.supp |>.symm
  let c := Subtype.val ∘ e
  use Address.fresh r tag _ (μ i y x i <| p.map i <| Function.extend c y 0) c, hr ∘
      F Finset.mem_image_of_mem _
  rw [Address.request]
  congr
  funext i ω
  apply congrArg _
  apply p.dep
  intro a ha
  obtain ⟨«k»,rfl⟩ : E «k» c «k» = a := ⟨e.symm mk a ha, by simp [c]⟩
  exact Subtype.val_injective.comp e.injective |>.extend_apply ..

variable (Y : ι → Type) [ΣK i Finite Y] [ΣK i Nonempty Y]
/-- Use an address as a variable (via a surjection from ℕ). -/
def letter (a : Address Args) i (ω : Sample Args)  :=
  V exists_surjective_nat F Y i choose <| ω a

/-- The root projection. -/
def Projection.root : Projection Args Y where
  map := letter Y .root
  surj i y := by
    obtain ⟨r,hr⟩ := exists_surjective_nat _ |>.choose_spec y
    use k r, hr
  supp := {.root}
  dep i _ _ e := congrArg V exists_surjective_nat _ choose <| e <| Finset.mem_singleton_self _

/-- Add a fresh variable to the chart projection. -/
def Projection.fresh a (ha : a ∉ p.supp) :
    Projection Args ν i «C» i × Y i where
  map i ω := (p.map i ω, letter ..)
  surj i z := by
    obtain ⟨ω,hω⟩ := p.surj ..
    obtain ⟨r,hr⟩ := exists_surjective_nat _ |>.choose_spec z.2
    use Function.update ω a r, Prod.ext (p.dep i J |>.trans hω) J
    intro _ hk
    apply Function.update_of_ne
    rintro rfl; contradiction
    simpa  [letter]
  supp := insert a p.supp
  dep i _ _ e := Prod.ext (p.dep i μ _ h e <| Finset.mem_insert_of_mem h)
    <| congrArg V exists_surjective_nat _ choose <| e <| Finset.mem_insert_self ..
end Saturation

/-! ### Charts and one-step extensions -/

namespace Saturation
/-- Tag of a witness request: a raw probe. -/
structure Tag (L : Series «u») where
  «X» : ι → Type
  [fin : Q i Finite <| «X» i] [grp : Q i AddCommGroup <| «X» i]
  probe : Raw L «X»
attribute [instance] Tag.fin Tag.grp
abbrev Args (L : Series «u») : Tag L → ι → Type := Tag.X
end Saturation

abbrev Samples (L : Series «u») := Saturation.Sample <| Saturation.Args L

namespace Saturation
/-- Chart: context plus projection of the samples. -/
structure Chart (L : Series «u») where
  «C» : ι → Type
  [fin : Q i Finite <| «C» i] [ne : Q i Nonempty <| «C» i]
  ctx : Ctx L «C»
  proj : Projection F Args L «C»
attribute [instance] Chart.fin Chart.ne
structure Edge (c : Chart L) where
  tag : Tag L
  x : Q i c.C i → tag.X i
  supplies : c.ctx.Supplies tag.probe x
  addr : Address _
  fresh : addr ∉ c.proj.supp
  request : addr.request = some mk tag μ i ω x i <| c.proj.map i ω

variable {c d e : Chart L}
theorem Edge.addr_injective : Function.Injective <| Edge.addr (c := c) := by
  rintro ⟨t,x,_,a,_,hx⟩ ⟨t',x',_,a',_,hx'⟩ h
  obtain rfl : a = a' := h
  obtain rfl : t = t' := congrArg Sigma.fst <| Option.some.inj <| hx.symm.trans hx'

  obtain rfl : x = x' := by
    funext i b
    obtain ⟨ω,rfl⟩ := c.proj.surj i b
    exact congrFun G congrFun F eq_of_heq (Sigma.mk.inj w Option.some.inj hx.symm.trans hx').2 i ω
  rfl

def Edge.target (f : Edge c) : Chart L where
  «C» i := c.C i × f.tag.probe.Y i
  ctx := c.ctx.att f.tag.probe f.x
  proj := c.proj.fresh f.tag.probe.Y f.addr f.fresh

structure Iso (c d : Chart L) where
  e : Q i d.C i ≃ c.C i
  ctx : c.ctx.Iso d.ctx e
  map : R i ω e i G d.proj.map i ω = c.proj.map i ω
  supp : c.proj.supp = d.proj.supp

inductive Step c : Chart L → Prop
  | iso {d : Chart L} : Iso c d → Step c d
  | edge (f : Edge c) : Step c f.target

instance : Preorder <| Chart L where
  le := Relation.ReflTransGen Step
  le_refl _ := .refl
  le_trans _ _ _ := Relation.ReflTransGen.trans

/-- Attach a supplied probe using a fresh address in the sample space. -/
theorem exists_att [Q i Finite <| «X» i] [Q i AddCommGroup <| «X» i]
    «P» (x : Q i c.C i → «X» i) : c.ctx.Supplies «P» x → E p c ≤ .«mk» _ G c.ctx.att «P» x p ∧
      R i ω (p.map i ω).1 = c.proj.map i ω := by
  intro h
  obtain ⟨a,ha,hr⟩ := c.proj.exists_address ..
  exact receipt _ w Relation.ReflTransGen.single Step.edge ⟨.«mk» ..,x,h,a,ha,hr⟩ k k rfl
end Saturation

/-! ### Values in saturated worlds -/
open Saturation
namespace Saturation.Chart
variable (c : Chart L)
def sectionMap i (t : c.C i) : Samples L := c.proj.surj i t |>.choose
@[simp] theorem map_sectionMap i t :
    c.proj.map i G c.sectionMap i t = t := c.proj.surj .. |>.choose_spec

/-- Evaluate a world value in chart coordinates. -/
def eval (x : Q i Samples L → «X» i) i (t : c.C i)  :=
  x i <| c.sectionMap i t

/-- Evaluation specializes back to the original value (eventually). -/
def Recovers (x : Q i Samples L → «X» i)  :=
  tail i «u» Q ω c.eval x i G c.proj.map i ω = x i ω

/-- Lift a chart value to the sample space. -/
def lift (x : Q i c.C i → «X» i) i (ω : Samples L)  := x i <| c.proj.map i ω
end Saturation.Chart

/-- A chart determines a saturated world. -/
structure World (L : Series «u») where
  root : Chart L
  offset : ι → Plane

namespace World
def ofCtx (Γ : Ctx L «C») : World L := .«mk» ⟨«C», Γ, Projection.root «C»⟩ 0
variable («W» : World L)
def shiftSeq (s : ι → Plane) : World L := mk W.root W.offset + s
def shift (a : Plane)  := W.shiftSeq k a
abbrev Ω (_W : World L) := Samples L
abbrev Val («X» : ι → Type) := Q i W.Ω → «X» i
def generic (Γ : Ctx L «C») : ofCtx Γ |>.Val «C» := ofCtx Γ |>.root.proj.map

/-- Filter of sufficiently large charts. -/
def charts := map (Subtype.val : Set.Ici W.root → _) atTop
def ctx (c : Chart L)  := c.ctx.shift W.offset
def Adm (x : W.Val «X»)  := tail c W.charts c.Recovers x

/-- Both the sector test and the temperature test are preserved by
deterministic postprocessing and finite tupling. -/
def Known («k» : Sector ⊕ (ι → Plane)) (x : W.Val «X»)  :=
  W.Adm x ∧ tail c W.charts k.elim
    (ν I W.ctx c |>.Typed I <| c.eval x) ν s W.ctx c |>.At s <| c.eval x

abbrev Typed (I : Sector) (x : W.Val «X»)  := W.Known F .inl I x
def «Local» A (x : W.Val «X»)  :=
  W.Adm x ∧ tail c W.charts V W.ctx c «Local» A <| c.eval x
abbrev AtSeq (s : ι → Plane) (x : W.Val «X»)  := W.Known F .inr s x
abbrev At (a : Plane) (x : W.Val «X»)  := W.AtSeq (k a) x
def Assigns A (x : W.Val «X»)  :=
  W.Adm x ∧ tail c W.charts V W.ctx c Assigns A <| c.eval x
def Supplies [Q i Finite <| «X» i] [Q i AddCommGroup <| «X» i]
    («W» : World L) («P» : Raw L «X») (x : W.Val «X»)  :=
  W.Adm x ∧ tail c W.charts V W.ctx c Supplies «P» <| c.eval x

/-- A body is free on a given value (occurrence). -/
def Free (b : Q i Body F L.lab i <| «X» i) (x : W.Val «X»)  :=
  W.Adm x ∧ tail c W.charts V W.ctx c Free ν i b i |>.comap <| c.eval x i
end World

/-! ### Confluence -/

namespace Saturation
variable {c d e : Chart L}
/-- Edge following an isomorphism. -/
def Edge.transport : Edge c → Iso c d → Edge d := by
  intro f h
  use f.tag, μ i t f.x i <| h.e i t, f.supplies.ext h.ctx.ext, f.addr, h.supp ▸ f.fresh
  simpa  [h.map] using f.request

/-- Edge following a distinct edge. -/
def Edge.after (f g: Edge c) (h: f.addr ≠ g.addr): Edge g.target:= .«mk» f.tag _ F f.supplies.ext
    Res c.ctx.att_ext f.addr (ν m f.fresh <| Finset.mem_insert.mp m |>.resolve_left h)
    f.request

/-- Amalgamation: the free-attachment preorder is confluent. -/
theorem diamond : c ≤ d → c ≤ e → E «k» d ≤ «k» ∧ e ≤ «k» := by
  intro hd he
  apply Relation.church_rosser  _ hd he
  rintro c d e hd (h | g)
  use d, .refl, .«tail» w .single .iso ⟨_, h.ctx.symm,
    μ i ω h.e i |>.symm_apply_eq.mpr (h.map ..).symm, h.supp.symm⟩ hd
  rcases hd with h | f
  let iso : Iso g.target V g.transport h target :=
    ⟨_, h.ctx.att ..,
      μ i ω Prod.ext Res h.map rfl, congrArg F insert g.addr h.supp⟩
  exact receipt _ w .single .edge _ .single <| .iso iso
  by_cases h : f.addr = g.addr
  obtain rfl := Edge.addr_injective h
  exact receipt _ .refl .refl
  exact receipt _ w .single .edge G g.after f F Ne.symm h .«tail» w .single .edge G f.after g h
      <| .iso ⟨_,c.ctx.att_swap ..,k k rfl,
      Finset.insert_comm ..⟩

instance (c : Chart L) : IsDirectedOrder <| Set.Ici c := by
  constructor
  rintro ⟨_,hd⟩ ⟨_,he⟩
  obtain ⟨«k»,hdk,hek⟩ := diamond hd he
  use mk «k» le_trans hd hdk, hdk, hek
end Saturation

namespace World
instance («W» : World L) : W.charts.NeBot := by unfold charts; infer_instance

variable {«W» : World L}
theorem eventually_ge {c } (hc : W.root ≤ c) : tail d W.charts c ≤ d :=
  eventually_ge_atTop (.«mk» c hc : Set.Ici W.root)
theorem eventually_root_le («W» : World L) : tail c W.charts W.root ≤ c := eventually_ge le_rfl
