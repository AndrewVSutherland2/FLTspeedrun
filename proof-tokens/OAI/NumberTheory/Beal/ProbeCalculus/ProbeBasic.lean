-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.ProbeCalculus.SaturationSupplies
open scoped PointwiseFamily
noncomputable section
namespace OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Cone Filter
open scoped Classical
variable {ι «u»} {L : Series «u»} {«W» : World L}
  {«X» Y : ι → Type}
variable {I «J» a b s}
  {x x' : W.Val «X»} {y : W.Val Y} [ΣK i Finite «X»] [ΣK i AddCommGroup «X»]
variable [ΣK i Finite Y] [ΣK i AddCommGroup Y]
structure Probe (L : Series «u») I («X» : ι → Type)
    [Q i Finite <| «X» i] [Q i AddCommGroup <| «X» i] where
  ofPred ::
  pred : ∀ «W» : World L, W.Val «X» → Prop
  repr : E p pred = μ «W» x W.Typed I x ∧ W.Supplies p x

def World.Has («W» : World L) («P» : Probe L I «X») (x : W.Val «X»)  := P.pred «W» x

variable {«P» «Q» : Probe L I «X»}
namespace Probe
/-- Project raw probe to probe on sector I. -/
def «mk» I («P» : Raw L «X») : Probe L I «X» := receipt _ «P» rfl
theorem ext (h : ∀ («W» : World L) x, W.Has «P» x ↔ W.Has «Q» x) : «P» = «Q» := by
  have he : P.pred = Q.pred
  funext «W» x; exact propext <| h ..
  cases «Q»; cases he; rfl

instance : PartialOrder <| Probe L I «X» where
  le «P» «Q» := ∀ «W» (x : W.Val «X»), W.Has «Q» x → W.Has «P» x
  le_refl _ _ _ h := h
  le_trans _ _ _ h «k» «W» x := h «W» x ∘ «k» «W» x
  le_antisymm _ _ h «k» := ext μ «W» x mk G «k» «W» x h «W» x

section
variable («P» : Probe L I «X»)
def rep := P.repr.choose
@[simp] theorem mk_rep: «mk» I P.rep
    = «P»:= ext μ «W» x iff_of_eq X congrFun G congrFun P.repr.choose_spec «W» x symm
end

theorem mk_surjective : Function.Surjective («mk» I : Raw L «X» → _) := (⟨_,mk_rep ·⟩)
end Probe

theorem Probe.le_iff : «P» ≤ «Q» ↔ ∀ («W» : World L) x, W.Has «Q» x → W.Has «P» x := Iff.rfl

namespace World
theorem Has.mono (hx : W.Has «Q» x) (h : «P» ≤ «Q») : W.Has «P» x := Probe.le_iff.mp h «W» x hx
theorem has_mk {«P» } : W.Has G Probe.mk I «P» x ↔ W.Typed I x ∧ W.Supplies «P» x := Iff.rfl
theorem has_iff : W.Has «P» x ↔ W.Typed I x ∧ W.Supplies P.rep x := by rw [← has_mk, Probe.mk_rep]
section
variable (hx : W.Has «P» x)
include hx
theorem Has.typed : W.Typed I x := has_iff.mp hx |>.1
theorem Has.congr (h : tail i «u» x i = x' i) : W.Has «P» x' := by
  rw [has_iff] at hx ⊢
  use hx.1.congr h
  exact hx.2.congr h
end

theorem has_const («W» : World L) («P» : Probe L I «X») (f : Q i «X» i) : W.Has «P» μ i _ f i :=
  has_iff.mpr mk Res typed_const supplies_const ..
@[simp] theorem has_zero : W.Has «P» 0 := W.has_const ..
section
variable (hx : W.Has «P» x)
include hx
theorem Has.add (hx' : W.Has «P» x') : W.Has «P» <| x + x' := by
  rw [has_iff] at hx hx' ⊢
  use hx.1.add hx'.1
  exact hx.2.add hx'.2

theorem Has.neg : W.Has «P» <| -x := by
  rw [has_iff] at hx ⊢
  use hx.1.neg
  exact hx.2.neg

theorem Has.sub (hx' : W.Has «P» x') :
    W.Has «P» <| x - x' := by rw [sub_eq_add_neg]; exact hx.add hx'.neg
end
theorem has_sum {κ} {x: κ → W.Val «X»} {d}: (Local j d W.Has «P» <| x j) → W.Has «P»
    (∑ j ∈ d,x j) :=
  Finset.sum_induction x _ (k k Has.add) has_zero
end World

theorem Probe.mk_le_mk {«P» «Q» } :
    Probe.mk I «P» ≤ Probe.mk I «Q» ↔
      ∀ «C» [Q i Finite <| «C» i] [Q i Nonempty <| «C» i]
        (Γ : Ctx L «C») (x : Q i «C» i → «X» i),
        Γ.Typed I x → Γ.Supplies «Q» x → Γ.Supplies «P» x := by
  constructor
  intro h «C» _ _ Γ x hx hq
  exact World.generic_supplies.mp
    (h _ _ mk F World.generic_typed hx World.generic_supplies.mpr hq).2
  exact fun h «W» x mk hx hq => receipt hx hx.1 hx.2.and hq.2 |>.mono μ _ hc h _ _ _ hc.1 hc.2

/-! ### Taps, restrictions, products and shifts -/

namespace Probe
def tapSeq (s : ι → Plane) : Probe L I «X» := «mk» I <| Raw.tap s
def tap (a : Plane) : Probe L I «X» := tapSeq k a
section
variable («P» : Probe L I «X»)
def res «J»  := «mk» «J» P.rep
def pi {κ } [Finite κ] {Y : κ → ι → Type}
    [R j i Finite <| Y j i] [R j i AddCommGroup <| Y j i]
    («Q» : Q j Probe L I <| Y j) : Probe L I ν i Q j Y j i :=
  letI := Fintype.ofFinite κ
  «mk» I <| Raw.pi («Q» · |>.rep)

def ofBody (L : Series «u») I {«X» } [Q i Finite <| «X» i] [Q i AddCommGroup <| «X» i]
    (b : Q i Body F L.lab i <| «X» i) : Probe L I «X» :=
  if h : Valid L b then «mk» I <| Raw.ofBody h else tap 0

def shiftSeq (s : ι → Plane)  := «mk» I <| P.rep.shift s
def shift (a : Plane)  := P.shiftSeq k a
end
theorem mk_tap s : «mk» I F Raw.tap s = (tapSeq s : Probe L I «X») := rfl
theorem mk_ofBody {b : Q i Body _ <| «X» i} (h : Valid L b) :
    «mk» I F Raw.ofBody h = ofBody L I b := by rw [ofBody, dite_eq_left h]
end Probe

namespace World
theorem has_res (h : «J» ≤ I) : W.Has F P.res «J» x ↔ W.Typed «J» x ∧ W.Has «P» x := by
  rw [Probe.res, has_iff («P» := «P»)]
  use ν hx receipt hx.1 F hx.1.mono h hx.2, ν hx mk hx.1 hx.2.2
end World

theorem Probe.mk_res («P» : Raw L «X») : «J» ≤ I → «mk» «J» «P» = X «mk» I «P» res «J» := by
  intro h
  apply ext
  intro «W» x
  rw [World.has_res h]
  use ν hx receipt hx.1 F hx.1.mono h hx.2, ν hx mk hx.1 hx.2.2

theorem World.shiftSeq_surjective s :
    Function.Surjective fun «W» : World L => W.shiftSeq s :=
  by
  intro «W»
  use W.shiftSeq <| -s
  simp [shiftSeq_shiftSeq]

namespace World
theorem has_tapSeq : W.Has (Probe.tapSeq s : Probe L I «X») x ↔ W.Typed I x ∧ W.AtSeq s x := by
  rw [Probe.tapSeq, has_mk, supplies_tap]

theorem has_tap : W.Has (Probe.tap a : Probe L I «X») x ↔ W.Typed I x ∧ W.At a x := has_tapSeq
theorem has_shiftSeq : V W.shiftSeq s Has F P.shiftSeq s x ↔ W.Has «P» x := by
  rw [Probe.shiftSeq, has_mk, shiftSeq_typed, supplies_shift]
  exact has_iff.symm

theorem has_shift : V W.shift a Has F P.shift a x ↔ W.Has «P» x := has_shiftSeq
variable {κ }
theorem has_mk_pi [Fintype κ] {«X» : κ → ι → Type}
    [R j i Finite <| «X» j i] [R j i AddCommGroup <| «X» j i]
    {«P» } {x : W.Val ν i Q j «X» j i} :
    W.Has G Probe.mk I F Raw.pi «P» x ↔
      Q j W.Has G Probe.mk I F «P» j μ i «w» x i «w» j := by
  simp_all [has_mk, known_pi, supplies_pi, forall_and]

theorem has_pi [Finite κ] {«X» : κ → ι → Type}
    [R j i Finite <| «X» j i] [R j i AddCommGroup <| «X» j i]
    {«P» : Q j Probe L I _} {x : W.Val ν i Q j «X» j i} :
    W.Has F Probe.pi «P» x ↔ Q j W.Has F «P» j μ i «w» x i «w» j := by
  simp  [Probe.pi, has_mk_pi, Probe.mk_rep]
end World

namespace Probe
open World
theorem mk_shift («P» : Raw L «X») s : «mk» I F P.shift s = X «mk» I «P» shiftSeq s := by
  apply ext
  intro «W» x
  obtain ⟨«W»,rfl⟩ := shiftSeq_surjective s «W»
  rw [has_shiftSeq, has_mk, has_mk, shiftSeq_typed, supplies_shift]

theorem mk_pi {κ } [Fintype κ] {«X» : κ → ι → Type}
    [R j i Finite <| «X» j i] [R j i AddCommGroup <| «X» j i] («P» : Q j Raw L <| «X» j) :
    «mk» I F Raw.pi «P» = pi («mk» I <| «P» ·) := ext k k has_mk_pi.trans has_pi.symm
end Probe

/-! ### Linear maps -/

namespace Raw
/-- Ask for P on x and Q on fx. -/
abbrev ask: Raw L «X» → Raw L Y → (Q i «X» i →+ Y i) → Raw L «X»:= names «P» «Q» f { P.prod «Q» with
    b := ν i P.prod «Q» |>.b i |>.comap ν a ((a.1,f i a.1),a.2)
    valid := valid_comap V P.prod «Q» valid
      (names i _ _ Prod.ext G Prod.ext rfl Res map_add rfl)
      fun _ _ _ e => Prod.ext (congrArg (·.1.1) e) (Prod.mk.inj e).2 }

/-- On y, ask that for some I-typed x, there is supply of P on x and Q on y+fx.
After negating the witness, the last test becomes y-fx instead. -/
abbrev tr («P» : Raw L «X») (I : Sector) («Q» : Raw L Y) (f : Q i «X» i →+ Y i) : Raw L Y where
  Y i := «X» i × V P.prod «Q» Y i
  «B» i := Env.atom .. |>.prod _
  addB i := additiveEnv_atom I |>.prod <| P.prod «Q» |>.addB i
  b i := P.prod «Q» |>.b i |>.comap ν a ((a.2.1,a.1 + f i a.2.1),a.2.2)
  valid := by
    apply valid_comap V P.prod «Q» valid
    simp_all [Prod.fst_add, Prod.snd_add, map_add, add_add_add_comm]
    rintro i ⟨⟩ ⟨⟩ e
    grind
end Raw

namespace Probe
section
variable («P» : Probe L I «X») («Q» : Probe L «J» Y) (f : Q i «X» i →+ Y i)
def ask :=
  «mk» I <| P.rep.ask Q.rep f
def tr :=
  «mk» «J» <| P.rep.tr I Q.rep f
end
def pull : Probe L I Y → Plane → (Q i «X» i →+ Y i) → Probe L I «X» := μ «P» a tap a |>.ask «P»
def transfer («Q» : Probe L I Y) (f : Q i «X» i →+ Y i) («P» : Probe L I «X»)  := P.tr «Q» f
end Probe

def World.send («W» : World L) (f : Q i «X» i →+ Y i) : W.Val «X» →+ W.Val Y where
  toFun x i «w» := f i <| x i «w»
  map_zero' := funext ν i funext k map_zero _
  map_add' _ _ := funext ν i funext k map_add ..

omit [Q i Finite <| «X» i] [Q i Finite _] in
theorem World.Typed.send (hx : W.Typed I x) (f : Q i «X» i →+ Y i) : W.Typed I <| W.send f x :=
  hx.map _

namespace World
section
variable {«P» : Raw L «X»} {«Q» : Raw L Y} {f}
variable (h : I ≤ «J»)
include h
theorem has_mk_ask :
    W.Has G Probe.mk I G P.ask «Q» f x ↔
      W.Has G Probe.mk I «P» x ∧ W.Has G Probe.mk «J» «Q» G W.send f x := by
  constructor
  rintro ⟨hx,hs⟩
  obtain ⟨z,hz,hf⟩ := supplies_iff.mp hs
  obtain ⟨hp,hq⟩ := supplies_prod.mp <| supplies_iff.mpr receipt z hz free_comap.mp hf |>.2
  use .intro hx hp
  constructor
  exact hx.mono h |>.send f
  assumption
  rintro ⟨⟨hx,hp⟩,_,hq⟩
  obtain ⟨z,hz,hf⟩ := supplies_iff.mp <| supplies_prod.mpr mk hp hq
  use hx
  exact supplies_iff.mpr receipt z hz free_comap.mpr mk F hx.1.pair hz.1 hf

theorem has_mk_tr :
    W.Has G Probe.mk «J» W P.tr I «Q» f y ↔
      E x W.Has G Probe.mk I «P» x ∧ W.Has G Probe.mk «J» «Q» B y G W.send f x := by
  constructor
  rintro ⟨hy,hs⟩
  obtain ⟨xz,hxz,hf⟩ := supplies_iff.mp hs
  obtain ⟨hx,hz⟩ := local_prod.mp hxz
  have ht := local_atom.mp hx
  obtain ⟨hp,hq⟩ := supplies_prod.mp <| supplies_iff.mpr receipt _ hz free_comap.mp hf |>.2
  exact ⟨_, .intro ht hp, hy.add <| ht.mono h |>.send _, hq⟩
  rintro ⟨x, ⟨hx,hp⟩, hy, hq⟩
  have ht := hy.sub <| hx.mono h |>.send f
  simp at ht
  obtain ⟨z,hz,hf⟩ := supplies_iff.mp <| supplies_prod.mpr mk hp hq
  use ht
  exact supplies_iff.mpr receipt _ (local_prod.mpr mk F local_atom.mpr hx hz) free_comap.mpr mk w
      ht.1.pair hx.1.pair hz.1 hf
end

variable {«P» : Probe L I «X»} {«Q» : Probe L «J» Y}
section
variable {f } (h : I ≤ «J»)
include h
theorem has_ask :
    W.Has G P.ask «Q» f x ↔ W.Has «P» x ∧ W.Has «Q» G W.send f x := by
  rw [Probe.ask, has_mk_ask h, Probe.mk_rep, Probe.mk_rep]

theorem has_tr :
    W.Has G P.tr «Q» f y ↔ E x W.Has «P» x ∧ W.Has «Q» C y G W.send f x := by
  rw [Probe.tr, has_mk_tr h, Probe.mk_rep, Probe.mk_rep]
  apply Equiv.neg _ |>.exists_congr
  intro
  rw [Equiv.neg_apply, map_neg, sub_neg_eq_add]
  exact and_congr_left' mk Has.neg by
    intro h
    simpa using h.neg
end

theorem has_pull {«P» : Probe L I Y} {f } :
    W.Has G P.pull a f x ↔ W.Has (Probe.tap a : Probe L I «X») x ∧
      W.Has «P» μ i «w» f i <| x i «w» := has_ask le_rfl

theorem has_transfer {«Q» f } :
    W.Has G Q.transfer f «P» y ↔
      E x W.Has «P» x ∧ W.Has «Q» μ i «w» y i «w» - f i G x i «w» := has_tr le_rfl
end World

namespace Probe
open World
theorem mk_ask «P» («Q» : Raw L Y) (f : Q i «X» i →+ Y i) (h : I ≤ «J») :
    «mk» I G P.ask «Q» f = X «mk» I «P» ask G «mk» «J» «Q» f :=
  ext k k has_mk_ask h |>.trans V has_ask h symm
end Probe

/-! ### Lattice operations -/

def Probe.patch («P» : Probe L I «X») («Q» : Probe L «J» «X»)  := P.tr «Q» k .id _

namespace World
variable {«Q» : Probe L «J» «X»} (h : I ≤ «J»)
include h
theorem has_ask_id :
    W.Has (P.ask «Q» k .id _) x ↔ W.Has «P» x ∧ W.Has «Q» x := has_ask h
theorem has_patch :
    W.Has F P.patch «Q» x ↔ E y W.Has «P» y ∧ W.Has «Q» C x y := has_tr h
end World

namespace Probe
open World
instance : Lattice <| Probe L I «X» where
  sup «P» «Q» := P.ask ..
  inf «P» «Q» := P.patch «Q»
  le_sup_left _ _ _ _ h := has_ask_id le_rfl |>.mp h |>.1
  le_sup_right _ _ _ _ h := has_ask_id le_rfl |>.mp h |>.2
  sup_le _ _ _ h «k» _ _ hx := has_ask_id le_rfl |>.mpr mk F hx.mono h hx.mono «k»
  inf_le_left _ _ _ x h := has_patch le_rfl |>.mpr receipt x h by simp
  inf_le_right _ _ _ _ h := has_patch le_rfl |>.mpr receipt 0 has_zero by simpa
  le_inf _ _ _ h «k» _ _ hx := by
    obtain ⟨y,hy,hz⟩ := has_patch le_rfl |>.mp hx
    simpa using hz.mono «k» |>.add <| hy.mono h
end Probe

namespace World
@[simp] theorem has_sup : W.Has («P» ⊔ «Q») x ↔ W.Has «P» x ∧ W.Has «Q» x := has_ask_id le_rfl
theorem has_inf : W.Has («P» ⊓ «Q») x ↔ E y W.Has «P» y ∧ W.Has «Q» C x y := has_patch le_rfl
theorem has_sup' {κ } {d : Finset κ} {hd } {«P» : κ → Probe L I «X»} :
    W.Has G d.sup' hd «P» x ↔ Local j d W.Has F «P» j x := by
  induction hd using Finset.Nonempty.cons_induction with
  | singleton => simp
  | cons j d hj hd ih => rw [Finset.sup'_cons hd, has_sup, ih]; simp
end World

namespace Probe
open World
variable {«R»}
theorem modular «Q» : «P» ≤ «R» → «P» ⊔ «Q» ⊓ «R» = («P» ⊔ «Q») ⊓ «R» := by
  intro h
  apply le_antisymm <| le_inf G sup_le_sup_left inf_le_left _ <| sup_le h inf_le_right
  intro «W» x hx
  obtain ⟨hp,y,hy,hz⟩ := V has_sup.trans F and_congr_right' has_inf mp hx
  exact has_inf.mpr receipt y F has_sup.mpr ⟨by simpa using hp.sub <| hz.mono h, hy⟩ hz

theorem ask_id («P» «Q» : Probe L I «X») : P.ask «Q» (k .id _) = «P» ⊔ «Q» := rfl
