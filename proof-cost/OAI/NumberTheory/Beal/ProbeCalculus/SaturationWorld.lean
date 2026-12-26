module -- Revised for ShortFLT9, adapted from OpenAI.
public import OAI.NumberTheory.Beal.ProbeCalculus.Decoupling
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Basic.Countable.Defs

@[expose] public noncomputable section
namespace OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Cone Filter
open scoped Classical

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)}
variable {C : ι → Type} [∀ i, Finite (C i)] [∀ i, Nonempty (C i)]
variable {I J K : Sector}

namespace Saturation

variable {ι : Type} {Tag : Type 1}

inductive Address (Args : Tag → ι → Type)
  | root
  | fresh (r : ℕ) (tag : Tag) (n : ℕ) (f : ∀ i, (Fin n → ℕ) → Args tag i)
      (children : Fin n → Address Args)

abbrev Sample (Args : Tag → ι → Type) := Address Args → ℕ

variable {Args : Tag → ι → Type}

def Address.nonce : Address Args → ℕ
  | .root => 0
  | .fresh r _ _ _ _ => r

def Address.request : Address Args → Option (Σ tag, ∀ i, Sample Args → Args tag i)
  | .root => none
  | .fresh _ tag _ f children => some ⟨tag, fun i ω => f i (ω ∘ children)⟩

/-- Projection of the sample space onto one chart. -/
structure Projection (Args : Tag → ι → Type) (C : ι → Type) where
  map : ∀ i, Sample Args → C i
  surj : ∀ i, Function.Surjective (map i)
  supp : Finset (Address Args)
  dep : ∀ i ⦃ω ω'⦄, Set.EqOn ω ω' supp → map i ω = map i ω'

variable {C : ι → Type} (p : Projection Args C)

/-- Coordinates request `(tag,x)` at some fresh address. -/
theorem Projection.exists_address (tag : Tag) (x : ∀ i, C i → Args tag i) :
    ∃ a ∉ p.supp, a.request = some ⟨tag, fun i ω => x i (p.map i ω)⟩ := by
  obtain ⟨r,hr⟩ := Infinite.exists_notMem_finset (p.supp.image Address.nonce)
  let n := Fintype.card p.supp
  let e : Fin n ≃ p.supp := (Fintype.equivFin p.supp).symm
  let c := Subtype.val ∘ e
  have hc := Subtype.val_injective.comp e.injective
  refine ⟨Address.fresh r tag n (fun i y => x i (p.map i (Function.extend c y 0))) c,
    fun h => hr (Finset.mem_image_of_mem _ h), ?_⟩
  rw [Address.request]
  congr 2
  funext i ω
  apply congrArg (x i)
  apply p.dep
  intro a ha
  obtain ⟨k,rfl⟩ : ∃ k, c k = a := ⟨e.symm ⟨a,ha⟩, by simp [c]⟩
  exact hc.extend_apply _ _ _

variable (Y : ι → Type) [∀ i, Finite (Y i)] [∀ i, Nonempty (Y i)]

/-- Use an address as a variable (via a surjection from ℕ). -/
def letter (a : Address Args) (i : ι) (ω : Sample Args) : Y i :=
  (exists_surjective_nat (Y i)).choose (ω a)

/-- The root projection. -/
def Projection.root : Projection Args Y where
  map := letter Y .root
  surj i y := by
    obtain ⟨r,hr⟩ := (exists_surjective_nat (Y i)).choose_spec y
    exact ⟨fun _ => r, hr⟩
  supp := {.root}
  dep i _ _ e := congrArg (exists_surjective_nat (Y i)).choose (e <| Finset.mem_singleton_self _)

/-- Add a fresh variable to the chart projection. -/
def Projection.fresh (a : Address Args) (ha : a ∉ p.supp) :
    Projection Args (fun i => C i × Y i) where
  map i ω := (p.map i ω, letter Y a i ω)
  surj i z := by
    obtain ⟨ω,hω⟩ := p.surj i z.1
    obtain ⟨r,hr⟩ := (exists_surjective_nat (Y i)).choose_spec z.2
    refine ⟨Function.update ω a r, Prod.ext ((p.dep i ?_).trans hω) ?_⟩
    · exact fun _ hk => Function.update_of_ne (by rintro rfl; contradiction) _ _
    · simpa only [letter, Function.update_self] using hr
  supp := insert a p.supp
  dep i _ _ e := Prod.ext (p.dep i (fun _ h => e (Finset.mem_insert_of_mem h)))
    (congrArg (exists_surjective_nat (Y i)).choose (e <| Finset.mem_insert_self ..))

end Saturation

/-! ### Charts and one-step extensions -/

namespace Saturation

/-- Tag of a witness request: a raw probe. -/
structure Tag (L : Series u) where
  X : ι → Type
  [fin : ∀ i, Finite (X i)] [grp : ∀ i, AddCommGroup (X i)]
  probe : Raw L X

attribute [instance] Tag.fin Tag.grp

abbrev Args (L : Series u) : Tag L → ι → Type := Tag.X

end Saturation

abbrev Samples (L : Series u) := Saturation.Sample (Saturation.Args L)

namespace Saturation

/-- Chart: context plus projection of the samples. -/
structure Chart (L : Series u) where
  C : ι → Type
  [fin : ∀ i, Finite (C i)] [ne : ∀ i, Nonempty (C i)]
  ctx : Ctx L C
  proj : Projection (Args L) C

attribute [instance] Chart.fin Chart.ne

structure Edge (c : Chart L) where
  tag : Tag L
  x : ∀ i, c.C i → tag.X i
  supplies : c.ctx.Supplies tag.probe x
  addr : Address (Args L)
  fresh : addr ∉ c.proj.supp
  request : addr.request = some ⟨tag, fun i ω => x i (c.proj.map i ω)⟩

variable {c d e : Chart L}

theorem Edge.addr_injective : Function.Injective (Edge.addr (c := c)) := by
  rintro ⟨t,x,_,a,_,hx⟩ ⟨t',x',_,a',_,hx'⟩ h
  obtain rfl : a = a' := h
  obtain rfl : t = t' := congrArg Sigma.fst (Option.some.inj (hx.symm.trans hx'))
  have hmap := eq_of_heq (Sigma.mk.inj (Option.some.inj (hx.symm.trans hx'))).2
  obtain rfl : x = x' := by
    funext i b
    obtain ⟨ω,rfl⟩ := c.proj.surj i b
    exact congrFun (congrFun hmap i) ω
  rfl

def Edge.target (f : Edge c) : Chart L where
  C i := c.C i × f.tag.probe.Y i
  ctx := c.ctx.att f.tag.probe f.x
  proj := c.proj.fresh f.tag.probe.Y f.addr f.fresh

structure Iso (c d : Chart L) where
  e : ∀ i, d.C i ≃ c.C i
  ctx : c.ctx.Iso d.ctx e
  map : ∀ i ω, e i (d.proj.map i ω) = c.proj.map i ω
  supp : c.proj.supp = d.proj.supp

inductive Step (c : Chart L) : Chart L → Prop where
  | iso {d : Chart L} : Iso c d → Step c d
  | edge (f : Edge c) : Step c f.target

instance : Preorder (Chart L) where
  le := Relation.ReflTransGen Step
  le_refl _ := .refl
  le_trans _ _ _ := Relation.ReflTransGen.trans

theorem Step.le (h : Step c d) : c ≤ d := Relation.ReflTransGen.single h

/-- Attach a supplied probe using a fresh address in the sample space. -/
theorem exists_att [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
    (P : Raw L X) (x : ∀ i, c.C i → X i) (h : c.ctx.Supplies P x) :
    ∃ p : Projection (Args L) (fun i => c.C i × P.Y i),
      c ≤ (⟨_, c.ctx.att P x, p⟩ : Chart L) ∧
      ∀ i ω, (p.map i ω).1 = c.proj.map i ω := by
  let t : Tag L := ⟨_, P⟩
  obtain ⟨a,ha,hr⟩ := c.proj.exists_address t x
  exact ⟨_, (Step.edge ⟨t,x,h,a,ha,hr⟩).le, fun _ _ => rfl⟩

end Saturation

/-! ### Values in saturated worlds -/
open Saturation

namespace Saturation.Chart

def sectionMap (c : Chart L) (i : ι) (t : c.C i) : Samples L := (c.proj.surj i t).choose

@[simp] theorem map_sectionMap (c : Chart L) (i : ι) (t : c.C i) :
    c.proj.map i (c.sectionMap i t) = t := (c.proj.surj i t).choose_spec

/-- Evaluate a world value in chart coordinates. -/
def eval (c : Chart L) (x : ∀ i, Samples L → X i) (i : ι) (t : c.C i) : X i :=
  x i (c.sectionMap i t)

/-- Evaluation specializes back to the original value (eventually). -/
def Recovers (c : Chart L) (x : ∀ i, Samples L → X i) : Prop :=
  ∀ᶠ i in u, ∀ ω, c.eval x i (c.proj.map i ω) = x i ω

/-- Lift a chart value to the sample space. -/
def lift (c : Chart L) (x : ∀ i, c.C i → X i) (i : ι) (ω : Samples L) : X i := x i (c.proj.map i ω)

end Saturation.Chart

/-- A chart determines a saturated world. -/
structure World (L : Series u) where
  root : Chart L
  offset : ι → Plane

namespace World

def ofCtx (Γ : Ctx L C) : World L := ⟨⟨C, Γ, Projection.root C⟩, 0⟩

def shiftSeq (W : World L) (s : ι → Plane) : World L := ⟨W.root, W.offset + s⟩

def shift (W : World L) (a : Plane) : World L := W.shiftSeq (fun _ => a)

abbrev Ω (_W : World L) := Samples L

abbrev Val (W : World L) (X : ι → Type) := ∀ i, W.Ω → X i

def generic (Γ : Ctx L C) : (ofCtx Γ).Val C := (ofCtx Γ).root.proj.map

/-- Filter of sufficiently large charts. -/
def charts (W : World L) : Filter (Chart L) := map (Subtype.val : Set.Ici W.root → _) atTop

def ctx (W : World L) (c : Chart L) : Ctx L c.C := c.ctx.shift W.offset

def Adm (W : World L) (x : W.Val X) : Prop := ∀ᶠ c in W.charts, c.Recovers x

/-- Both the sector test and the temperature test are preserved by
deterministic postprocessing and finite tupling. -/
def Known (W : World L) (k : Sector ⊕ (ι → Plane)) (x : W.Val X) : Prop :=
  W.Adm x ∧ ∀ᶠ c in W.charts, k.elim
    (fun I => (W.ctx c).Typed I (c.eval x)) (fun s => (W.ctx c).At s (c.eval x))

abbrev Typed (W : World L) (I : Sector) (x : W.Val X) : Prop := W.Known (.inl I) x

def Local (W : World L) (A : ∀ i, Env (X i)) (x : W.Val X) : Prop :=
  W.Adm x ∧ ∀ᶠ c in W.charts, (W.ctx c).Local A (c.eval x)

abbrev AtSeq (W : World L) (s : ι → Plane) (x : W.Val X) : Prop := W.Known (.inr s) x

abbrev At (W : World L) (a : Plane) (x : W.Val X) : Prop := W.AtSeq (fun _ => a) x

def Assigns (W : World L) (A : ∀ i, Env (X i)) (x : W.Val X) : Prop :=
  W.Adm x ∧ ∀ᶠ c in W.charts, (W.ctx c).Assigns A (c.eval x)

def Supplies [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
    (W : World L) (P : Raw L X) (x : W.Val X) : Prop :=
  W.Adm x ∧ ∀ᶠ c in W.charts, (W.ctx c).Supplies P (c.eval x)

/-- A body is free on a given value (occurrence). -/
def Free (W : World L) (b : ∀ i, Body (L.lab i) (X i)) (x : W.Val X) : Prop :=
  W.Adm x ∧ ∀ᶠ c in W.charts, (W.ctx c).Free (fun i => (b i).comap (c.eval x i))

end World

/-! ### Confluence -/

namespace Saturation

variable {c d e : Chart L}

/-- Edge following an isomorphism. -/
def Edge.transport (f : Edge c) (h : Iso c d) : Edge d where
  tag := f.tag
  x i t := f.x i (h.e i t)
  supplies := f.supplies.ext h.ctx.ext
  addr := f.addr
  fresh := h.supp ▸ f.fresh
  request := by simpa only [h.map] using f.request

/-- Edge following a distinct edge. -/
def Edge.after (f g : Edge c) (h : f.addr ≠ g.addr) : Edge g.target where
  tag := f.tag
  x i p := f.x i p.1
  supplies := f.supplies.ext (c.ctx.att_ext ..)
  addr := f.addr
  fresh := fun m => f.fresh ((Finset.mem_insert.mp m).resolve_left h)
  request := f.request

/-- Amalgamation: the free-attachment preorder is confluent. -/
theorem diamond (hd : c ≤ d) (he : c ≤ e) : ∃ k, d ≤ k ∧ e ≤ k := by
  refine Relation.church_rosser (r := Step) ?_ hd he
  rintro c d e hd (h | g)
  · let back : Iso e c := ⟨fun i => (h.e i).symm, h.ctx.symm,
      fun i ω => (h.e i).symm_apply_eq.mpr (h.map i ω).symm, h.supp.symm⟩
    exact ⟨d, .refl, .tail (.single (.iso back)) hd⟩
  rcases hd with h | f
  · let iso : Iso g.target (g.transport h).target :=
      ⟨fun i => (h.e i).prodCongr (Equiv.refl _), h.ctx.att _ _,
        fun i ω => Prod.ext (h.map i ω) rfl, congrArg (insert g.addr) h.supp⟩
    exact ⟨_, .single (.edge (g.transport h)), .single (.iso iso)⟩
  by_cases h : f.addr = g.addr
  · obtain rfl := Edge.addr_injective h
    exact ⟨_, .refl, .refl⟩
  · let swap : Iso (f.after g h).target (g.after f (Ne.symm h)).target :=
      ⟨fun _ => swap3 .., c.ctx.att_swap .., fun _ _ => rfl, Finset.insert_comm ..⟩
    exact ⟨_, .single (.edge (g.after f (Ne.symm h))),
      .tail (.single (.edge (f.after g h))) (.iso swap)⟩

instance (c : Chart L) : IsDirectedOrder (Set.Ici c) := by
  constructor
  rintro ⟨_,hd⟩ ⟨_,he⟩
  obtain ⟨k,hdk,hek⟩ := diamond hd he
  exact ⟨⟨k,le_trans hd hdk⟩, hdk, hek⟩

end Saturation

namespace World

instance (W : World L) : W.charts.NeBot := by unfold charts; infer_instance

variable {W : World L}

theorem eventually_ge {c : Chart L} (hc : W.root ≤ c) : ∀ᶠ d in W.charts, c ≤ d :=
  eventually_ge_atTop (⟨c,hc⟩ : Set.Ici W.root)

theorem eventually_root_le (W : World L) : ∀ᶠ c in W.charts, W.root ≤ c := eventually_ge le_rfl

end World

end OAI.NumberTheory.Beal.ProbeCalculus
