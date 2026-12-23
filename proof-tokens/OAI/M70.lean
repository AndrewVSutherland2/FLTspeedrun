import OAI.NumberTheory.Beal.ProbeCalculus.ReadLogic
-- From OAI/NumberTheory/Beal/ProbeCalculus/ProbeBasic.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
-- From OAI/NumberTheory/Beal/ProbeCalculus/ProbeValuation.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
-- From OAI/NumberTheory/Beal/ProbeCalculus/ReadInterpolation.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
-- From OAI/NumberTheory/Beal/ProbeCalculus/ProbeShift.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
-- From OAI/NumberTheory/Beal/ProbeCalculus/ProbeAngular.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
-- From OAI/NumberTheory/Beal/ProbeCalculus/ReadBridge.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
noncomputable section
namespace OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Cone Classical
section

variable {ι «u»} {L : Series «u»} {«W» : World L}
  {«X» Y : ι → Type}
  {I «J» a b s}
  {x x' : W.Val «X»} {y : W.Val Y} [Q i Finite F «X» i] [Q i AddCommGroup F «X» i]
  [Q i Finite F Y i] [Q i AddCommGroup F Y i]

structure Probe (L : Series «u») I («X» : ι → Type)
    [Q i Finite <| «X» i] [Q i AddCommGroup <| «X» i] where
  ofPred ::
  pred : ∀ «W» : World L, W.Val «X» → Prop
  repr : E p pred = μ «W» x W.Typed I x ∧ W.Supplies p x
def World.Has «W»  («P» : Probe L I «X») x   := P.pred «W» x
variable {«P» «Q» : Probe L I «X»}
namespace Probe
/-- Project raw probe to probe on sector I. -/
def «mk» I («P» : Raw L «X») : Probe L I «X» := receipt _ «P» rfl

theorem ext (h : ∀ («W» : World L) x, W.Has «P» x ↔ W.Has «Q» x) : «P» = «Q» := by
  have he : P.pred = Q.pred
  funext ; exact propext <| h ..
  cases «Q»; cases he; rfl

instance : PartialOrder <| Probe L I «X» where
  le «P» «Q» := ∀ «W» (x : W.Val «X»), W.Has «Q» x → W.Has «P» x
  le_refl _ _ _ h := h
  le_trans _ _ _ h «k» «W» x := h «W» x ∘ «k» «W» x
  le_antisymm _ _ h «k» := ext μ «W» x mk G «k» «W» x h «W» x
variable («P» )
def rep := P.repr.choose

@[simp] theorem mk_rep: «mk» I P.rep
    = «P»:= ext μ «W» x iff_of_eq X congrFun G congrFun P.repr.choose_spec «W» x symm
theorem mk_surjective : Function.Surjective («mk» I : Raw L «X» → _) := (⟨_,mk_rep ·⟩)
end Probe
theorem Probe.le_iff : «P» ≤ «Q» ↔ ∀ («W» : World L) x, W.Has «Q» x → W.Has «P» x := Iff.rfl
namespace World
theorem Has.mono (hx : W.Has «Q» x) (h : «P» ≤ «Q») : W.Has «P» x := by tauto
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
  Finset.sum_induction x _ (μ _ _ Has.add) has_zero
end World

open Filter Saturation OAI.NumberTheory.Beal.ProbeCalculus.World in
theorem Probe.mk_le_mk {«P» «Q» } :
    Probe.mk I «P» ≤ Probe.mk I «Q» ↔
      ∀ «C» [Q i Finite <| «C» i] [Q i Nonempty <| «C» i]
        (Γ : Ctx L «C») (x : Q i «C» i → «X» i),
        Γ.Typed I x → Γ.Supplies «Q» x → Γ.Supplies «P» x := by
  constructor
  intro h «C» _ _ Γ x hx hq
  exact World.generic_supplies.mp
    (h _ _ mk F (fun h => local_atom.mp <| lift_local   le_rfl <| h.mono k
        Env.local_atom.mpr) hx World.generic_supplies.mpr hq).2
  exact fun h «W» x mk hx hq => receipt hx hx.1 hx.2.and hq.2 |>.mono μ _ hc h _ _ _ hc.1 hc.2
/-! ### Taps, restrictions, products and shifts -/
namespace Probe
def tapSeq (s : ι → Plane) : Probe L I «X» := «mk» I <| Raw.tap s
def tap (a : Plane) : Probe L I «X» := tapSeq k a
variable («P» )
def res «J»  := «mk» «J» P.rep

def pi {κ } [Finite κ] {Y : κ → ι → Type}
    [R j i Finite <| Y j i] [R j i AddCommGroup <| Y j i]
    («Q» : Q j Probe L I <| Y j) : Probe L I ν i Q j Y j i :=
  letI := Fintype.ofFinite κ
  «mk» I <| Raw.pi («Q» · |>.rep)

def ofBody (L : Series «u») I {«X» } [Q i Finite <| «X» i] [Q i AddCommGroup <| «X» i]
    (b : Q i Body F L.lab i <| «X» i) : Probe L I «X» :=
  if h : Valid L b then «mk» I <| Raw.ofBody h else tap 0
def shiftSeq s   := «mk» I <| P.rep.shift s
def shift a   := P.shiftSeq k a
theorem mk_tap s : «mk» I F Raw.tap s = (tapSeq s : Probe L I «X») := rfl

theorem mk_ofBody {b : Q i Body _ <| «X» i} (h : Valid L b) :
    «mk» I F Raw.ofBody h = ofBody L I b := by rw [ofBody, dite_eq_left h]
end Probe

theorem World.has_res (h : «J» ≤ I) : W.Has F P.res «J» x ↔ W.Typed «J» x ∧ W.Has «P» x := by
  rw [ has_iff («P» := «P»)]
  use ν hx receipt hx.1 F hx.1.mono h hx.2, ν hx mk hx.1 hx.2.2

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
  simp  [Probe.pi, has_mk_pi]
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
    «mk» I F Raw.pi «P» = pi («mk» I <| «P» ·) := ext μ _ _ has_mk_pi.trans has_pi.symm
end Probe

/-! ### Linear maps -/

/-- Ask for P on x and Q on fx. -/
abbrev Raw.ask: Raw L «X» → Raw L Y → (Q i «X» i →+ Y i) → Raw L «X»:= names «P» «Q» f
    { P.prod «Q» with
    b := ν i P.prod «Q» |>.b i |>.comap ν a ((a.1,f i a.1),a.2)
    valid := valid_comap V P.prod «Q» valid
      (names i _ _ Prod.ext G Prod.ext rfl Res map_add rfl)
      fun _ _ _ e => Prod.ext (congrArg (·.1.1) e) (Prod.mk.inj e).2 }

/-- On y, ask that for some I-typed x, there is supply of P on x and Q on y+fx.
After negating the witness, the last test becomes y-fx instead. -/
abbrev Raw.tr («P» : Raw L «X») (I : Sector) («Q» : Raw L Y) (f : Q i «X» i →+ Y i) : Raw L Y where
  Y i := «X» i × V P.prod «Q» Y i
  «B» i := Env.atom .. |>.prod _
  addB i := additiveEnv_atom I |>.prod <| P.prod «Q» |>.addB i
  b i := P.prod «Q» |>.b i |>.comap ν a ((a.2.1,a.1 + f i a.2.1),a.2.2)
  valid := by
    apply valid_comap V P.prod «Q» valid
    simp_all [Prod.fst_add, Prod.snd_add, map_add, add_add_add_comm]
    rintro i   e
    grind
namespace Probe
variable («P» ) («Q» : Probe L «J» Y) (f )

def ask :=
  «mk» I <| P.rep.ask Q.rep f

def tr :=
  «mk» «J» <| P.rep.tr I Q.rep f
def pull : Probe L I Y → Plane → (Q i «X» i →+ Y i) → Probe L I «X» := μ «P» a tap a |>.ask «P»
def transfer («Q» : Probe L I Y) f  («P» : Probe L I «X»)  := P.tr «Q» f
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
  (h : I ≤ «J»)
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
variable  {«Q» : Probe L «J» Y}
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
  ext μ _ _ has_mk_ask h |>.trans V has_ask h symm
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
@[simp] theorem World.has_sup : W.Has («P» ⊔ «Q») x ↔ W.Has «P» x ∧ W.Has «Q» x := has_ask_id le_rfl
theorem World.has_inf : W.Has («P» ⊓ «Q») x ↔ E y W.Has «P» y ∧ W.Has «Q» C x y := has_patch le_rfl

theorem World.has_sup' {κ } {d : Finset κ} {hd } {«P» : κ → Probe L I «X»} :
    W.Has G d.sup' hd «P» x ↔ Local j d W.Has F «P» j x := by
  induction hd using Finset.Nonempty.cons_induction with
  | singleton => simp
  | cons j d hj hd ih => rw [Finset.sup'_cons hd, has_sup, ih]; simp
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
end Probe
end
section

 
variable {ι «u»} {L : Series «u»} {«W» : World L}
  {«X» Y «C» : ι → Type} [Q i Finite F «C» i] [Q i Nonempty F «C» i]
  {I «J» a b c x} [Q i Finite F «X» i] [Q i AddCommGroup F «X» i]
  [Q i Finite F Y i] [Q i AddCommGroup F Y i]
namespace Raw
/-- The context on a free sector-I port and seed, carrying the probe itself. -/
@[simps]

def port («P» : Raw L «X») (I : Sector) : Ctx L ν i «X» i × P.Y i where
  A i := Env.atom I _ |>.prod <| P.B i
  b := P.b
  sep := P.sep
variable («P» : Raw L «X»)
def len (I : Sector)  := V P.port I price - P.seed.price

theorem typed_port I : P.port I |>.Typed I k Prod.fst :=
  .of_forall k Env.local_atom.mp Env.local_fst

theorem supplies_port I : P.port I |>.Supplies «P» k Prod.fst :=
  Ctx.Occurs.supplies receipt _ (.of_forall k Env.local_snd) Ctx.free_valid P.valid
      <| .of_forall k by
  use 0
  simp; exact Body.comap_id _ |>.symm
end Raw
namespace Ctx
/-- Exchange seeds and change variable in the port. -/
def portSwap {A «G» U «V» : Type} [AddCommGroup «G»] (x : A → «G») :
    (A × «G» × «V») × U ≃ (A × «G» × U) × «V» where
  toFun z := P(z.1.1, x z.1.1 + z.1.2.1, z.2) z.1.2.2
  invFun z := P(z.1.1, -x z.1.1 + z.1.2.1, z.2) z.1.2.2
  left_inv _ := by simp
  right_inv _ := by simp

theorem port_swap «P» «Q» {Γ : Ctx L «C»} {x : Q i «C» i → «X» i} (hx : Γ.Typed I x) :
    (V Γ.prod F P.port I att «Q» μ i z -x i z.1 + z.2.1).Iso
      (V Γ.prod F Q.port I att «P» μ i z x i z.1 + z.2.1)
      (portSwap <| x ·) where
  env := by
    refine hx.mono μ i hi Env.isIso_iff.mpr mk J J
    rintro «J» _ _ ⟨⟨hc,hy,hv⟩,hu⟩
    use receipt hc (additiveEnv_atom I |>.add G Env.local_atom.mpr hi hc hy) hu, hv
    rintro «J» _ _ ⟨⟨hc,hy,hu⟩,hv⟩
    have ha := additiveEnv_atom («X» := «X» i) I
    use receipt hc G ha.add F ha.neg G Env.local_atom.mpr hi hc hy hv, hu
  body := .of_forall ν i by
    simp  [
      Function.comp_def, portSwap]
    grind

variable {Γ : Ctx L «C»} {x : Q i «C» i → «X» i}
  («P») {«Q» }

theorem port_mixed : Γ.Typed I x → Γ.Supplies «Q» x → V Γ.prod F Q.port I inc «P»
    (μ i z x i z.1 + z.2.1) + Q.len I =
      V P.port I inc «Q» (k Prod.fst) + P.len I := by
  intro hx hq
  have h : V Γ.prod F P.port I inc «Q» (μ i z -x .. + z.2.1) =
      (P.port I).inc .. :=
    V hq.neg.ext w Γ.prod_ext_left P.port I inc_add _ |>.trans
      <| inc_prod_right ..
  rw [← h, inc, inc, port_swap «P» «Q» hx |>.price, price_prod, price_prod]
  unfold Raw.len
  abel

theorem port_reciprocity («P» «Q» : Raw L «X») I :
    V Q.port I inc «P» (k Prod.fst) + Q.len I =
      V P.port I inc «Q» (k Prod.fst) + P.len I := by
  rw [← port_mixed «P» (.of_forall fun _ _ _ _ => rfl : P.seed.Typed I μ i _ T 0 F «X» i) <|
    supplies_const ..]
  simp
  rw [ inc_prod_right ..]

/-- The universal increment bound. -/
def inc_le_port (hx : Γ.Typed I x) (hq : Γ.Supplies «Q» x) := Γ.inc_le_inc_add _ «P» x _ |>.trans
    <| le_of_eq <| add_right_cancel
      <| port_mixed «P» hx hq |>.trans (port_reciprocity ..).symm
end Ctx
namespace Probe
variable («P» : Probe L I «X»)

/-- Length, the port cost above seed cost. -/
def len := P.rep.len I
theorem len_def : P.len = P.rep.len I := rfl

theorem port_inc_eq_zero {«P» «Q» : Raw L «X»} :
    V Q.port I inc «P» (k Prod.fst) = 0 ↔ «mk» I «P» ≤ «mk» I «Q» := by
  rw [mk_le_mk]
  constructor
  intro h _ _ _ Γ x hx hq _ _ _ Δ f he
  exact le_antisymm F (Ctx.inc_le_port «P» F hx.ext he <| hq.ext he).trans h.le <| Δ.inc_nonneg _ _
  exact ν h (h _ _ _ F Q.typed_port I <| Q.supplies_port I).inc

theorem len_mk I («P» : Raw L «X») : X «mk» I «P» len = P.len I := by
  have h := Ctx.port_reciprocity «P» X «mk» I «P» rep I
  rwa [port_inc_eq_zero.mpr <| by simp, port_inc_eq_zero.mpr <| by simp,
    zero_add, zero_add] at h
variable {«P» «Q» : Probe L I «X»}

theorem len_strictMono : StrictMono (len : Probe L I «X» → Asymptotic «u») := by
  intro «P» «Q» h
  obtain ⟨«P»,rfl⟩ := mk_surjective «P»
  obtain ⟨«Q»,rfl⟩ := mk_surjective «Q»
  have e := Ctx.port_reciprocity «Q» «P» I
  rw [port_inc_eq_zero.mpr h.le] at e
  have hpos  :=
    lt_of_le_of_ne (P.port I |>.inc_nonneg _ _) <| Ne.symm <| mt port_inc_eq_zero.mp h.not_ge
  grind [len_mk]
theorem len_mono : Monotone (len : Probe L I «X» → Asymptotic «u») := len_strictMono.monotone
variable (h : «P» ≤ «Q»)
include h

theorem eq_of_len (hl : P.len = Q.len) : «P» = «Q» :=
  h.eq_or_lt.resolve_right ν «k» len_strictMono «k» |>.ne hl

theorem eq_of_len_le (hl : Q.len ≤ P.len) : «P» = «Q» :=
  eq_of_len h <| le_antisymm F len_mono h hl
end Probe
/-! ### The modular valuation -/
namespace Raw
variable («P» : Raw L «X») («Q» : Raw L Y) (f : Q i «X» i →+ Y i)

theorem seed_ask : X P.ask «Q» f seed = V P.prod «Q» seed := by
  refine Ctx.ext rfl <| funext ν i J
  simp [ Function.comp_def]

theorem seed_tr I : (P.tr I «Q» f).seed = X P.ask «Q» f port I := by
  refine Ctx.ext rfl <| funext ν i J
  simp [ Function.comp_def]

def trEquiv i : Y i × «X» i × P.Y i × Q.Y i ≃ («X» i × P.Y i) × Y i × Q.Y i where
  toFun z := ((z.2.1,z.2.2.1),(z.1 + f i z.2.1,z.2.2.2))
  invFun z := (z.2.1 - f i z.1.1,z.1.1,z.1.2,z.2.2)
  left_inv _ := by simp
  right_inv _ := by simp

theorem len_ask I :
    X P.ask «Q» f len I = P.len I + V P.port I inc «Q» μ i z f i z.1 := by
  rw [len, len, Ctx.inc,  (⟨.of_forall fun _ _ _ _ => and_assoc,
    .of_forall ν i by
        simp
        rfl⟩ : P.ask «Q» f |>.port I |>.Iso _
      k Equiv.prodAssoc ..).price, seed_ask, seed_price_prod]
  abel

theorem len_ask_add_tr: I ≤ «J» → X P.ask «Q» f len I + (P.tr I «Q» f).len «J» = P.len I
    + Q.len «J»:= by
  intro h
  unfold len
  rw [seed_tr, (⟨.of_forall ν i Env.isIso_iff.mpr ⟨by
        rintro _ _ _ ⟨hy,hx,hp,hq⟩
        use .intro hx hp
        constructor
        exact ν «k» congrArg₂ _ F hy «k» <| congrArg _ <| hx <| h.trans «k»
        assumption, by
        rintro _ _ _ ⟨⟨hx,hp⟩,hy,hq⟩
        use ν «k» congrArg₂ _ F hy «k» <| congrArg _ <| hx <| h.trans «k», hx, hp, hq⟩,
    .of_forall ν i by
        simp
        rfl⟩ : V V P.port I prod F Q.port «J» Iso (P.tr .. |>.port «J»)
            <| trEquiv «P» «Q» f).price, Ctx.price_prod, seed_ask, seed_price_prod]
  abel
end Raw

def Probe.cap («P» : Probe L I «X») a   :=
  P.len - (Probe.tap a : Probe L I «X»).len
namespace Probe
variable («P» «Q» : Probe L I «X»)
def defect := («P» ⊔ «Q»).len - Q.len
def Close d   := P.defect «Q» ≤ d ∧ Q.defect «P» ≤ d

theorem len_ask_add_tr  («Q» : Probe L «J» Y) f : I ≤ «J» → X P.ask «Q» f len +
    X P.tr «Q» f len = P.len + Q.len :=
  by
  intro h
  simpa [ask, tr, len_mk, len_def «P», len_def «Q»] using P.rep.len_ask_add_tr Q.rep f h

theorem len_sup_add_len_inf : («P» ⊔ «Q»).len + («P» ⊓ «Q»).len = P.len + Q.len :=
  len_ask_add_tr «P» «Q» _ le_rfl

theorem defect_mk I («P» «Q» : Raw L «X») :
    X «mk» I «P» defect G «mk» I «Q» = V Q.port I inc «P» k Prod.fst := by
  rw [defect, sup_comm, ← ask_id, ← mk_ask _ _ _ le_rfl, len_mk, len_mk,
    Raw.len_ask, add_sub_cancel_left]
  rfl
end Probe

theorem Ctx.inc_le_defect {«P» «Q» } {Γ : Ctx L «C»} {x : Q i «C» i → «X» i} : Γ.Typed I x →
    Γ.Supplies «Q» x → Γ.inc «P» x ≤ X Probe.mk I «P» defect G Probe.mk I «Q» :=
  by simp_all [Probe.defect_mk, inc_le_port]

/-! ### Defect and approximation -/

variable {«P» «Q»  : Probe L I «X»}

theorem Probe.defect_nonneg («P» «Q» : Probe L I «X») : Z P.defect «Q» := sub_nonneg.mpr <| len_mono
  le_sup_right

@[simp] theorem Probe.defect_eq_zero : P.defect «Q» = 0 ↔ «P» ≤ «Q» := by
  rw [defect, sub_eq_zero, ← sup_eq_right]
  use ν h eq_of_len le_sup_right h.symm |>.symm, congrArg len

@[simp] theorem Probe.defect_le_zero : P.defect «Q» ≤ 0 ↔ «P» ≤ «Q» := by
  rw [← defect_eq_zero]
  use (le_antisymm · <| defect_nonneg _ _), Eq.le
@[simp] theorem Probe.defect_self («P» : Probe L I «X») : P.defect «P» = 0 := by simp

theorem Probe.defect_of_ge : «Q» ≤ «P» → P.defect «Q» = P.len - Q.len := by
  intro h
  rw [defect, sup_eq_left.mpr h]

theorem Probe.defect_eq_sub_inf («P» «Q» : Probe L I «X») : P.defect «Q» = P.len -
    («P» ⊓ «Q»).len := by
  rw [defect, sub_eq_sub_iff_add_eq_add, len_sup_add_len_inf]

theorem Probe.len_sub_le_defect («P» «Q» : Probe L I «X») : P.len - Q.len ≤ P.defect «Q» :=
  sub_le_sub_right F len_mono le_sup_left _

theorem Probe.defect_mono {P' Q' } : «P» ≤ P' → Q' ≤ «Q» → P.defect «Q» ≤ P'.defect Q' := by
  intro hp hq
  calc
    _ ≤ P'.defect «Q» := sub_le_sub_right F len_mono G sup_le_sup_right hp _ _
    _ ≤ P'.defect Q' := by
      rw [defect_eq_sub_inf, defect_eq_sub_inf]
      exact sub_le_sub_left F len_mono G inf_le_inf_left _ hq _

theorem Probe.defect_sup_right («P» «Q» «R»: Probe L I «X»): («P» ⊔ «R»).defect («Q» ⊔ «R»)
    ≤ P.defect «Q»:= by
  convert defect_mono («P» := «P») le_rfl <| le_sup_left using 1
  rw [defect, defect, sup_assoc, sup_eq_right.mpr le_sup_right]
theorem Probe.cap_nonneg (h : tap a ≤ «P») : Z P.cap a := sub_nonneg.mpr <| len_mono h
theorem Probe.defect_tap_right (h : tap a ≤ «P») : P.defect F tap a = P.cap a := defect_of_ge h

theorem Probe.defect_triangle («P» «Q» «R»: Probe L I «X»): P.defect «R» ≤ P.defect «Q»
    + Q.defect «R»:= by
  apply le_of_sub_nonpos
  rw [sub_add_eq_sub_sub_swap, sub_nonpos, defect, defect, sub_sub_sub_cancel_right]
  exact len_sub_le_defect _ _ |>.trans <| defect_sup_right _ _ _

/-- Supply of probes is closed under approximation in defect. -/
theorem World.has_of_approx : W.Typed I x → (Q ε OVal ε → E «Q» W.Has «Q» x ∧ P.defect «Q»
    ≤ Asymptotic.const «u» ε) → W.Has «P» x :=
  by
  intro hx h
  rw [has_iff]
  use hx, hx.1
  filter_upwards [W.eventually_root_le, hx.1, hx.2] with c hc r ht
  intro D _ _ Δ f he
  refine le_antisymm (Asymptotic.le_of_forall_le_add_const μ ε hε J) <| Δ.inc_nonneg _ _
  obtain ⟨«Q»,hq,hd⟩ := h ε hε
  apply (Ctx.inc_le_defect F ht.ext he <| (has_iff.mp hq).2.eval hc r |>.ext he).trans
  rwa [Probe.mk_rep, Probe.mk_rep, zero_add]

/-! ### Lengths of products -/

theorem Raw.port_pi {κ } [Fintype κ] {«X» : κ → ι → Type}
    [R j i Finite <| «X» j i] [R j i AddCommGroup <| «X» j i] I («P» : Q j Raw L <| «X» j) :
    (Ctx.pi ν j «P» j |>.port I).Iso (pi «P» |>.port I)
      k Equiv.arrowProdEquivProdArrow .. |>.symm := ⟨.of_forall fun i _ _ _ =>
        by
  constructor
  intro h j
  simp_all
  exact h.2 j
  exact ν h ⟨ν «k» funext ν j h j |>.1 «k», (h · |>.2)⟩,
    .of_forall ν i by
        simp
        rfl⟩

theorem Probe.len_pi {κ } [Fintype κ] {«X» : κ → ι → Type}
    [R j i Finite <| «X» j i] [R j i AddCommGroup <| «X» j i] («P» : Q j Probe L I <| «X» j) :
    V pi «P» len = S j V «P» j len := by
  have he := mk_pi (I := I) («P» · |>.rep)
  simp at he
  rw [← he, len_mk]
  simp_rw [len_def]
  unfold Raw.len
  rw [Raw.port_pi .. |>.price, Ctx.price_pi, Raw.seed_price_pi, Finset.sum_sub_distrib]
end
section
section
variable {ι «u» } {L : Series «u»} {«W» : World L}
  {«X» Y «Z» : ι → Type}
  {A : Q i Env F «X» i} {«B» : Q i Env F Y i}
  {I} {a b c } 
  {D : ι → Type} [Q i Finite F D i] [Q i Nonempty F D i]
  {H }  
  {Γ : Ctx L D}
namespace Ctx
theorem request_more (Γ : Ctx ..) p (x : Q i D i → «X» i)
    (b : Q i Body F L.lab i _) :
    V Γ.more b request p x = X Γ.request p x more ν i b i |>.comap Prod.fst := by
  apply Ctx.ext
  funext; simp
  funext
  simpa   using add_right_comm ..

variable {b : Q i Body F L.lab i F D i}
  (h : Γ.Free b)
include h

theorem Free.price_add c :
    (Γ.more ν i b i + c i).price = V Γ.more c price := by
  simpa  [more_more, add_comm _] using V h.ext F Γ.more_ext c price

theorem Free.charge p (x : Q i D i → «X» i) :
    V Γ.more b charge p x = Γ.charge p x := by
  change (Γ.more b |>.request ..).price - _ - _ = (Γ.request ..).price - _ - _
  rw [request_more, V h.ext Res Γ.request_ext price, h.price]
end Ctx
namespace Read
open Ctx

variable [Q i Finite F «X» i] [Q i Nonempty F «X» i]
    {«R» «S» : Read L A} {b c : Q i Body F L.lab i F «X» i}

def Realizes («R» : Read L A) (b : Q i Body F L.lab i <| «X» i)  :=
  ∀ ⦃D ⦄ [Q i Finite <| D i] [Q i Nonempty <| D i]
    ⦃Γ : Ctx L D⦄ ⦃x ⦄,
    Γ.Assigns A x →
    Γ.eval «R» x = (Γ.more ν i b i |>.comap <| x i).price - Γ.price
variable {x}

/-- Can evaluate a sup by adding the realizing body first. -/
theorem Realizes.eval_sup (h : R.Realizes b) (hx : Γ.Assigns A x) «S» :
    Γ.eval («R» ⊔ «S») x =
      Γ.eval «R» x + (Γ.more ν i b i |>.comap <| x i).eval «S» x := by
  rw [sup_comm, Ctx.eval_sup hx, h hx, w h hx.ext Res Γ.request_ext]
  let c i := b i |>.comap <| x i
  simp  [← Function.comp_def, ← Body.comap_comap, ← request_more]
  change (Γ.request ..).price - _ - _ + _ =
    V Γ.more c price - _ + C C (Γ.more c |>.request ..).price _ _
  abel

theorem realizes_bot : (⊥ : Read L A).Realizes k 0 := by
  intro D _ _ Γ x hx
  simp  [eval_bot hx,  free_zero Γ |>.price]

theorem Realizes.sup : R.Realizes b → S.Realizes c → («R» ⊔ «S»).Realizes ν i b i + c i := by
  intro h «k» D _ _ Γ x hx
  rw [h.eval_sup hx, h hx, «k» (x := x) <| hx.ext <| Γ.more_ext _, more_more]
  simp

theorem realizes_finset_sup {κ } {d : Finset κ}
    {«R» : κ → Read L A} {b : κ → Q i Body ..} (h : Local j d V «R» j Realizes <| b j) :
    d.sup «R» |>.Realizes (fee j  d b j ·) := by
  classical
  induction d using Finset.induction with
  | empty => simpa using realizes_bot ..
  | insert j d hj ih =>
    simp  [ Finset.sum_insert hj]
    exact (h j <| by simp).sup <| ih μ «k» hk by
      apply h «k»
      simp [hk]

theorem Realizes.cost : R.Realizes b → R.cost = Asymptotic.mk «u» ν i Body.tap _ 0 id
    + b i |>.cost <| A i :=
  by
  intro h
  rw [Read.cost, h <| assigns_base .., price_base]
  simp
  rfl

theorem Realizes.comap [Q i Finite <| Y i] [Q i Nonempty <| Y i]
    (h : R.Realizes b) {f } (hf : tail i «u» V «B» i «Local» F A i <| f i) :
    (R.comap f : Read L «B»).Realizes ν i b i |>.comap <| f i := by
  intro D _ _ Γ x hx
  rw [eval_comap hx, h <| hx.map hf]
  simp  [ Function.comp_def]

theorem realizes_add_tap_zero_iff (f : Q i «X» i → Y i) :
    R.Realizes (ν i Body.tap _ 0 F f i + b i) ↔ R.Realizes b := by
  refine forall_congr' ν D forall_congr' k forall_congr' k forall_congr' ν Γ forall_congr' ν x
      imp_congr_right ν hx J
  simp
  rw [← Free.price_add F hx.2.map f ν i b i |>.comap _]
  rfl
variable (h : R.Realizes b)
include h

theorem Realizes.add_tap_zero (f : Q i «X» i → Y i) :
    R.Realizes ν i Body.tap _ 0 F f i + b i := realizes_add_tap_zero_iff f |>.mpr h

theorem Realizes.congr (hbc : tail i «u» b i = c i) : R.Realizes c := by
  intro D _ _ Γ x hx
  rw [h hx]
  exact congrArg (· - Γ.price) <| price_congr rfl <| hbc.mono μ _ hi by simp  [ hi]

theorem Realizes.of_frame (he: Q ε OVal ε → tail i «u» V b i FrameLE F c i ε
    ∧ V c i FrameLE F b i ε) :
    R.Realizes c := by
  intro D _ _ Γ x hx
  rw [h hx]
  have p : FLE .. := μ ε he' he ε he' |>.mono k And.left
  have q : FLE .. := μ ε he' he ε he' |>.mono k And.right
  exact congrArg (· - Γ.price) <| le_antisymm
    (price_le_of_fle rfl <| p.comap x |>.add_left Γ.b)
    <| price_le_of_fle rfl <| q.comap x |>.add_left Γ.b

theorem Realizes.ub («k» : S.Realizes c) {d }
    (he : tail i «u» V b i FrameLE F c i <| d i) : R.UB «S» <| Asymptotic.mk «u» d := by
  intro D _ _ Γ x hx
  rw [h hx, «k» hx, sub_add_eq_add_sub]
  apply sub_le_sub _ le_rfl
  apply Asymptotic.mk_mono
  filter_upwards [he, Γ.sep] with i hi hs
  exact hi.comap _ |>.add_left _ |>.cost _ F hs.add_right _ <| hs.add_right _

theorem Realizes.le («k» : S.Realizes c) (he : tail i «u» b i ≤ c i) : «R» ≤ «S» := by
  apply le_iff_ub_zero.mpr
  exact h.ub «k» <| he.mono k Body.frameLE_of_le
end Read
section
variable [Q i Finite F Y i] [Q i AddCommGroup F Y i]
  {b : Q i Body F L.lab i F Y i}

abbrev ProbeRequest.ofBody : Valid L b → (Q i «X» i → Y i) → ProbeRequest L «X» :=
  ν h .«mk» _ <| Raw.ofBody h

theorem Read.realizes_mk_ofBody [Q i Finite <| «X» i] [Q i Nonempty <| «X» i]
    (h : Valid L b) f :
    X «mk» A G ProbeRequest.ofBody h f Realizes ν i b i |>.comap <| f i := by
  intro D _ _ Γ x hx
  rw [Ctx.eval_mk hx]
  simp
  exact Γ.inc_ofBody h _
end
/-! ### Taps -/
section
variable {«X» Y : Type}

open scoped Classical in
/-- Encode the values of f in a finite abelian group even for infinite target. -/
def tapCode : («X» → Y) → «X» → «X» → ZMod 2 := names f x z if f x = f z then 1 else 0

theorem tapCode_eq {f : «X» → Y} {x x' } : tapCode f x = tapCode f x' ↔ f x = f x' := by
  constructor
  intro h
  simpa [tapCode] using congrFun h x'
  exact ν h funext ν z by unfold tapCode; rw [h]
end
variable [Q i Finite F «X» i]

abbrev ProbeRequest.tap (s : ι → Plane) (f : Q i «X» i → Y i) : ProbeRequest L «X» :=
  ofBody F valid_tap s (tapCode <| f ·)
variable [Q i Nonempty F «X» i]

def Read.tap (a : Plane) (f : Q i «X» i → Y i) : Read L A := «mk» A <| ProbeRequest.tap
    G Function.const _ a f
namespace World
variable {x}

theorem sees_tap {f : Q i «X» i → Y i} :
    W.Sees (Read.tap a f : Read L A) x ↔
      W.Assigns A x ∧ W.At a μ i «w» f i <| x i «w» := by
  apply and_congr_right
  intro
  rw [supplies_tap]
  use ν h h.of_factors <| .of_forall names _ _ _ tapCode_eq.mp, ν h h.of_factors <|
    .of_forall names _ _ _ tapCode_eq.mpr
end World
namespace Read
theorem realizes_tap a (f : Q i «X» i → Y i) :
    (tap a f : Read L A).Realizes (Body.tap _ a <| f ·) := by
  refine realizes_mk_ofBody .. |>.congr
    <| .of_forall k J
  simp
  exact le_antisymm (Body.tap_mono _ _ μ _ _ tapCode_eq.mpr)
    <| Body.tap_mono _ _ μ _ _ tapCode_eq.mp

@[simp] theorem tap_zero (f : Q i «X» i → Y i) : (tap 0 f : Read L A) = ⊥ := by
  apply ext
  intro «W» x hx
  simp [World.sees_tap,  hx.zero.map f]

theorem cost_tap_atom a :
    (tap a k id : Read L (Env.atom I <| «X» ·)).cost =
      Asymptotic.mk «u» ν i I.width (ν r max G temp r a 0) *
        Real.log w Nat.card «X» i := by
  rw [realizes_tap .. |>.cost]
  refine Asymptotic.mk_congr <| .of_forall ν i J
  beta_reduce
  rw [add_comm, ← Body.taps_singleton, ← Body.taps_singleton ..,
    ← Body.taps_union, Finset.singleton_union, Costs.cost_atom _ _ _ <| Finset.insert_nonempty ..]
  simp [Sector.w_pair]

variable [Q i Finite F Y i] [Q i Nonempty F Y i]
  {f : Q i Y i → «X» i}
    (hf : tail i «u» V «B» i «Local» F A i F f i)
include hf

theorem comap_tap a (g : Q i «X» i → «Z» i) :
    ((tap a g : Read L A).comap f : Read L «B») =
      tap a μ i y g i <| f i y := by
  apply ext
  intro «W» x hx
  simp [World.sees_comap hf, World.sees_tap,  hx.map hf]
end Read

/-! ### Raising a read -/

abbrev ProbeRequest.shift (p : ProbeRequest L «X») (s : ι → Plane) : ProbeRequest L «X» :=
  .«mk» _ F p.P.shift s p.f

/-- Raise the ticket and at the same time raise the letter. -/
def Read.raise («R» : Read L A) t   :=
  tap F up t (k id) ⊔ «mk» A (R.rep.shift k up t)
namespace World
open Read
variable {«R» : Read L A} {x}

theorem sees_raise {t } (ht : Z t) : W.Sees F R.raise t x ↔ (W.shift <| -up t).Sees «R» x := by
  rw [raise]
  conv_rhs => rw [← Read.mk_rep «R»]
  let s : ι → Plane := k up t
  let localVal := W.shiftSeq <| -s
  rw [sees_sup, sees_tap, sees_mk, sees_mk, (by
    change localVal.Assigns .. ↔ _
    rw [assigns_shift, neg_neg, assigns_iff, and_assoc]
    exact and_congr_right k ⟨ν h ⟨At.cool h k by simpa, h⟩, And.right⟩ : (W.shift
      _).Assigns .. ↔ W.Assigns .. ∧ W.At ..), and_and_and_comm, and_self, ← and_assoc]
  apply and_congr Iff.rfl
  change _ ↔ localVal.Supplies ..
  rw [← supplies_shift («W» := W.shiftSeq _) ,
    shiftSeq_shiftSeq, neg_add_cancel, shiftSeq_zero]
end World
namespace Read
open Ctx

 
theorem cost_raise («R» : Read L A) {t } : Z t → V R.raise t cost = R.cost + (tap
    F up t k id : Read L A).cost :=
  by
  intro ht
  let Γ := base L A
  let s : ι → Plane := k up t
  have hx := assigns_base L A
  let b i := Body.tap F L.lab i F up t (id : «X» i → «X» i)
  rw [raise, cost, realizes_tap .. |>.eval_sup hx, add_comm]
  simp
  apply congrArg₂ _ _ rfl
  rw [eval_mk (hx.ext <| Γ.more_ext b : Γ.more b |>.Assigns A k id), (Ctx.ext (by
    funext; simp) <| by funext; simp [b,Γ,s,add_comm] : Γ.more b = V Γ.shift s more Γ.b), (by
    change Γ.shift s |>.At ..
    simpa [at_shift] using hx.2.cool <| .of_forall μ _ _ by simpa [s] : Γ.shift s |>.Free
      Γ.b).charge]
  exact Γ.inc_shift ..
end Read
/-! ### Bounds for taps -/
section
variable {«X» Y : Type}

theorem mean_prod [Finite «X»] [Finite Y] [Nonempty Y] (f : «X» → ℝ) :
    (∑' z : «X» × Y, f z.1) / Nat.card («X» × Y) = (∑' x , f x) / Nat.card «X» := by
  let := Fintype.ofFinite «X»
  let := Fintype.ofFinite Y
  simp only [tsum_fintype, Fintype.sum_prod_type, Finset.sum_const,
     nsmul_eq_mul, ← Finset.mul_sum, Fintype.card_prod,
    Nat.cast_mul, Nat.card_eq_fintype_card]
  rw [mul_comm _ T F Fintype.card Y ℝ]
  apply mul_div_mul_left
  positivity
end
variable {x}

theorem Read.eval_move_tap_le (hx : Γ.Assigns A x) a b {f }
    (hf : tail i «u» V A i Typed I <| f i) (c : Q i Y i → ℝ)
    (hc : tail i «u» ∀ s : Finset _, T s F Set _ ⊆ Set.range F f i →
        fee y  s Real.exp (-c i y) ≤ 1) :
    Γ.eval (tap a f : Read L A) x ≤ Γ.eval (tap b f : Read L A) x +
      Asymptotic.mk «u» ν i I.width (ν r max (temp r a - temp r b) 0) *
          cap (∑' z, c i G f i G x i z) w Nat.card D i := by
  rw [realizes_tap a f hx, realizes_tap b f hx, sub_add_eq_add_sub]
  apply Asymptotic.mk_mono
  filter_upwards [Γ.sep, hx.typed hf, hc] with i hg hi hc
  simp
  let g := f i ∘ x i
  have h := Costs.cost_taps_le F hg.add_right W Body.tap _ b g hi
    F Finset.singleton_nonempty b (by simp [add_assoc, g, Function.comp_def]) {a} _
    μ s hs hc s <| hs.trans <| Set.range_comp_subset_range ..
  rw [ Finset.union_comm, Finset.singleton_union,
      Sector.w_singleton, Sector.w_pair_sub, Sector.w_pair] at h
  simp at h
  exact (Costs.cost_mono _ F hg.add_right _ (hg.add_right _ |>.add_right _)
    <| add_le_add Res Body.le_add le_rfl).trans h

theorem Read.tap_ub a b {f : Q i «X» i → Y i} (hf : tail i «u» V A i Typed I <| f i) :
    (tap a f : Read L A).UB G tap b f
      <| Asymptotic.mk «u» ν i I.width (ν r max (temp r a - temp r b) 0) *
          Real.log V Set.range F f i ncard := by
  intro D _ _ Γ x hx
  have mean i (c : ℝ) : (∑' _ : D i, c) / Nat.card F D i = c
  let := Fintype.ofFinite <| D i
  simp
  suffices hc : tail i «u» ∀ s : Finset <| Y i, T s F Set _ ⊆ Set.range F f i →
      fee _y  s Real.exp _ ≤ 1 by
    simpa only [mean] using eval_move_tap_le hx a b hf
      (μ i _ Real.log V Set.range F f i ncard) hc
  refine .of_forall names i s hs J
  have hp : T 0 ℝ < V Set.range F f i ncard
  exact_mod_cast Set.ncard_pos .. |>.mpr <| Set.range_nonempty _
  rw [Finset.sum_const, nsmul_eq_mul, Real.exp_neg, Real.exp_log hp,
    ← div_eq_mul_inv, div_le_one hp]
  exact_mod_cast Set.ncard_le_ncard hs ..

theorem Read.tap_bound a b {f } (hf : tail i «u» V A i Typed I <| f i)
    (c : Q i Y i → ℝ)
    (hc : tail i «u» ∀ s : Finset _, T s F Set _ ⊆ Set.range F f i →
        fee y  s Real.exp (-c i y) ≤ 1) :
    (tap a f : Read L A).Bound G tap b f
      <| Asymptotic.mk «u» ν i I.width (ν r max (temp r a - temp r b) 0) *
          cap (∑' x, c i G f i x) w Nat.card «X» i := by
  intro «T»
  have hx := Ctx.assigns_base L A
  rw [sup_comm .., sup_comm _ «T», cost, cost, Ctx.eval_sup hx, Ctx.eval_sup hx, add_assoc]
  apply add_le_add le_rfl
  simpa only [id_eq, mean_prod (c _ <| f _ ·)] using
    eval_move_tap_le F hx.ext W Ctx.request_ext _ T.rep _ a b hf c hc
end

variable {ι} {«u» : Ultrafilter ι} {L : Series «u»}
  {«X» Y : ι → Type} {A : Q i Env F «X» i} {a b c D} [Q i Finite F D i] [Q i Nonempty F D i] {Γ :
      Ctx L D}

/-- Keep the port, seed and wiring of a request, and install another valid body. -/
abbrev ProbeRequest.rebody (p : ProbeRequest L «X»)
    {b : Q i Body _ <| p.Y i × p.P.Y i} (h : Valid L b) : ProbeRequest L «X» :=
  .«mk» _ {p.P with b , valid := h} p.f

/-! ### Interpolation -/

theorem Ctx.price_slide {t } (ht : t ∈ Set.Icc 0 1)
    {Γ₀ Γ₁ Γm : Ctx L D} : Γ₀.A = Γm.A → Γ₁.A = Γm.A → (tail i «u» Body.Slide t F Γ₀.b i
        F Γ₁.b i <| Γm.b i) → Γm.price ≤ C 1 t • Γ₀.price + t • Γ₁.price :=
  by
  intro e₀ e₁ h
  simp  [price, e₀, e₁]
  apply Asymptotic.mk_mono
  filter_upwards [h, Γ₀.sep, Γ₁.sep, Γm.sep] with i hi h₀ h₁ hm
  exact Costs.cost_slide _ hi ht h₀ h₁ hm

theorem mix_eq (t : ℝ) (x : Asymptotic «u») :
    C 1 t • x + t • x = x := by rw [← add_smul, sub_add_cancel, one_smul]

theorem Ctx.price_shift_mix (Γ : Ctx L D) {t : ℝ} : c = C 1 t • a + t • b →
    (Γ.shift k c).price =
      C 1 t • (Γ.shift k a).price + t • (Γ.shift k b).price := by
  intro h
  simp  [price_shift, h, Costs.drift_mix, Asymptotic.mk_add, Asymptotic.mk_const_mul]
  rw [add_add_add_comm _, mix_eq]
namespace Read
variable [Q i Finite F «X» i] [Q i Nonempty F «X» i]
  {R₀ R₁ Rm S₀ S₁ Sm : Read L A} {t}

/-- Interpolate the actual requests. The endpoints and interpolant share the same port,
seed environment and wiring. Only the body changes. -/
structure Blend t R₀ R₁ Rm where
  p : ProbeRequest ..
  b₁ : Q i Body _ <| p.Y i × p.P.Y i
  bm : Q i Body _ <| p.Y i × p.P.Y i
  v₁ : Valid L b₁
  vm : Valid L bm
  e₀ : R₀ = «mk» A p
  e₁ : R₁ = «mk» A F p.rebody v₁
  em : Rm = «mk» A F p.rebody vm
  slide : tail i «u» Body.Slide t F p.P.b i F b₁ i <| bm i
  «fee» : (p.rebody vm).P.seed.price =
    C 1 t • p.P.seed.price + t • (p.rebody v₁).P.seed.price

def Interp t  (R₀ R₁ Rm : Read L A)  :=
  Q ε OVal ε →
    ∃ S₀ S₁ Sm , Nonempty (Blend t S₀ S₁ Sm) ∧
      S₀.UB R₀ G Asymptotic.const «u» ε ∧ S₁.UB R₁ G Asymptotic.const «u» ε ∧
      Rm.UB Sm G Asymptotic.const «u» ε
variable {x}

theorem Interp.eval : Interp t R₀ R₁ Rm → t ∈ Set.Icc 0 1 → Γ.Assigns A x → Γ.eval Rm x ≤
    C 1 t • Γ.eval R₀ x + t • Γ.eval R₁ x :=
  by
  intro h ht hx
  apply Asymptotic.le_of_forall_le_add_const
  intro ε hε
  obtain ⟨S₀,S₁,Sm,⟨«k»⟩,h₀,h₁,hm⟩ := h _ <| half_pos hε
  apply hm hx |>.trans
  have hLocal : Γ.eval Sm x ≤ C 1 t • Γ.eval S₀ x + t • Γ.eval S₁ x
  simp  [k.e₀, k.e₁, k.em]
  simp only [Ctx.eval_mk hx,  Ctx.inc, smul_sub, sub_add_sub_comm, mix_eq, k.fee]
  refine sub_le_sub G sub_le_sub J le_rfl le_rfl
  exact Ctx.price_slide ht rfl rfl <| k.slide.mono μ _ hi Body.Slide.refl _ |>.add
      <| hi.comap _
  have hk := hLocal.trans <| add_le_add
    G smul_le_smul_of_nonneg_left F h₀ hx F sub_nonneg.mpr ht.2
    <| smul_le_smul_of_nonneg_left F h₁ hx ht.1
  rw [smul_add, smul_add, add_add_add_comm, mix_eq] at hk
  apply add_le_add hk le_rfl |>.trans
  rw [add_assoc, ← map_add, add_halves]

theorem Blend.interp : Blend t R₀ R₁ Rm → Interp t R₀ R₁ Rm := by
  intro h ε hε
  have «k» : Z Asymptotic.const «u» ε := Asymptotic.const_nonneg.mpr hε.le
  exact ⟨_,_,_,.intro h,ub_refl _ |>.weaken «k»,ub_refl _ |>.weaken «k»,ub_refl _ |>.weaken «k»⟩

theorem blend_refl t («R» : Read L A) : Nonempty <| Blend t «R» «R» «R» := .intro ⟨R.rep, _, _,
  R.rep.P.valid, R.rep.P.valid, mk_rep _ |>.symm, mk_rep _ |>.symm,
    mk_rep _ |>.symm, .of_forall k .refl _, mix_eq .. |>.symm⟩
variable (h : Interp t R₀ R₁ Rm) (ht : t ∈ Set.Icc 0 1)

include h ht in
theorem Interp.cost :
    Rm.cost ≤ C 1 t • R₀.cost + t • R₁.cost := h.eval ht <| Ctx.assigns_base ..

theorem Interp.mono : Interp t R₀ R₁ Rm → R₀ ≤ S₀ → R₁ ≤ S₁ → Sm ≤ Rm → Interp t S₀ S₁ Sm := by
  intro h h₀ h₁ hm ε hε
  obtain ⟨_,_,_,«k»,k₀,k₁,km⟩ := h ε hε
  exact ⟨_,_,_, «k», k₀.mono le_rfl h₀, k₁.mono le_rfl h₁, km.mono hm le_rfl⟩

include h ht in
theorem Interp.le_sup : Rm ≤ R₀ ⊔ R₁ := by
  apply le_of_eval
  intro D _ _ Γ x hx he
  simpa  [he] using
    h.mono (S₀ := R₀ ⊔ R₁) (S₁ := R₀ ⊔ R₁) le_sup_left le_sup_right le_rfl |>.eval ht hx
theorem interp_refl t («R» : Read L A) : Interp t «R» «R» «R» := blend_refl .. |>.some.interp

theorem Interp.sup : Interp t R₀ R₁ Rm → Interp t S₀ S₁ Sm → Interp t (R₀ ⊔ S₀) (R₁ ⊔ S₁)
    (Rm ⊔ Sm) :=
  by
  intro h «k» ε hε
  obtain ⟨_,_,_,⟨bh⟩,h₀,h₁,hm⟩ := h _ <| half_pos hε
  obtain ⟨_,_,_,⟨bk⟩,k₀,k₁,km⟩ := «k» _ <| half_pos hε
  rw [← add_halves ε, map_add]
  exact ⟨_,_,_, by
    let p := bh.p.join bk.p
    let q := bh.p.rebody bh.v₁ |>.join <| bk.p.rebody bk.v₁
    let m := bh.p.rebody bh.vm |>.join <| bk.p.rebody bk.vm
    refine .intro ⟨p, _, _, q.P.valid, m.P.valid, J, J, J, J, J⟩
    rw [bh.e₀, bk.e₀,  mk_join]
    rw [bh.e₁, bk.e₁, ← mk_join]
    rw [bh.em, bk.em, ← mk_join]
    filter_upwards [bh.slide, bk.slide] with i hi ki
    exact hi.comap _ |>.add <| ki.comap _
    change m.P.seed.price = C 1 t • p.P.seed.price + t • q.P.seed.price
    simp  [m, p, q,  Raw.seed_price_prod, bh.fee, bk.fee]
    exact add_add_add_comm .., h₀.sup k₀, h₁.sup k₁, hm.sup km⟩

theorem interp_finset_sup {κ } {d : Finset κ} {R₀ R₁ Rm : κ → Read L A}
    (h: Local j d Interp t F R₀ j F R₁ j <| Rm j) : Interp t F d.sup R₀ F d.sup R₁ <| d.sup Rm := by
  classical
  induction d using Finset.induction with
  | empty => simpa using interp_refl t _
  | insert j d hj ih =>
    simpa  using (h j <| by simp).sup <| ih μ «k» hk by
      apply h «k»
      simp [hk]

theorem interp_of_approx (h : Q ε OVal ε →
    ∃ S₀ S₁ Sm , Interp t S₀ S₁ Sm ∧
      S₀.UB R₀ G Asymptotic.const «u» ε ∧ S₁.UB R₁ G Asymptotic.const «u» ε ∧
      Rm.UB Sm G Asymptotic.const «u» ε) :
    Interp t R₀ R₁ Rm := by
  intro ε hε
  obtain ⟨_,_,_,«k»,h₀,h₁,hm⟩ := h _ <| half_pos hε
  obtain ⟨_,_,_,bk,k₀,k₁,km⟩ := «k» _ <| half_pos hε
  rw [← add_halves ε, map_add]
  exact ⟨_,_,_, bk, k₀.trans h₀, k₁.trans h₁, hm.trans km⟩

theorem interp_ofBody [Q i Finite <| Y i] [Q i AddCommGroup <| Y i]
    {p q m } (f : Q i «X» i → Y i)
    (hp : Valid L p) (hq : Valid L q) (hm : Valid L m)
    (h : tail i «u» Body.Slide t F p i F q i <| m i) :
    Interp t G «mk» A G .ofBody hp f G «mk» A G .ofBody hq f <| «mk» A <| .ofBody hm f := by
  refine Blend.interp ⟨_, _, _, _, _,
    rfl, rfl, rfl, h.mono μ _ hi hi.comap _, J⟩
  change (Raw.ofBody hm).seed.price =
    C 1 t • (Raw.ofBody hp).seed.price + t • (Raw.ofBody hq).seed.price
  simp [Raw.seed_price_ofBody]

theorem interp_tap (f : Q i «X» i → Y i) (h : c = C 1 t • a + t • b) :
    Interp t (tap a f : Read L A) G tap b f <| tap c f := by
  subst c
  exact interp_ofBody _ _ _ _
    <| .of_forall k Body.slide_tap ..
end Read
end
open Filter
section

variable {ι } {«u»} {L : Series «u»} {«W» : World L}
  {«X»  : ι → Type}
  {A : Q i Env F «X» i} 
  {«C» I «J»} {a b  : Plane} {s t }
  {x  : W.Val «X»}  [Q i Finite F «X» i] [Q i AddCommGroup F «X» i]
namespace Raw
variable {b : Q i Body F L.lab i F «X» i}

/-- Seedless port context. -/
def naked (I : Sector) (h : Valid L b) : Ctx L «X» where
  A i := Env.atom I _
  b
  sep := valid_sep h

theorem naked_iso I (h : Valid L b) :
    naked I h |>.Iso (ofBody h |>.port I) k Equiv.prodPUnit _ := ⟨.of_forall fun _ _ _ _ =>
        ⟨And.left, (.intro · Env.rel_refl)⟩,
    .of_forall k rfl⟩
end Raw
namespace Probe
section
variable {b : Q i Body F L.lab i F «X» i}

theorem len_ofBody I : Valid L b → (ofBody L I b).len = Asymptotic.mk «u» ν i b i |>.cost
    <| Env.atom I _ :=
  by
  intro h
  rw [← mk_ofBody h, len_mk, Raw.len, Raw.naked_iso .. |>.price, Raw.seed_price_ofBody, sub_zero]
  rfl

theorem res_ofBody : Valid L b → «J» ≤ I → (ofBody L I b).res «J» = ofBody L «J» b := by
  intro h hji
  rw [← mk_ofBody h, ← mk_res _ hji, mk_ofBody]

theorem shiftSeq_ofBody I (h : Valid L b) s :
    (ofBody L I b).shiftSeq s = ofBody L I ν i b i |>.shift <| s i := by
  simp [← mk_ofBody h, ← mk_ofBody <| valid_shift h s, ← mk_shift, Raw.ofBody]
end

abbrev tapPort (L : Series «u») (I : Sector) «X»
    [Q i Finite <| «X» i] [Q i AddCommGroup <| «X» i] (s : ι → Plane) : Ctx L «X» :=
  Raw.naked I <| valid_tap s

theorem ofBody_tap s :
    ofBody L I (ν i Body.tap _ F s i (id : «X» i → «X» i)) = tapSeq s :=
  mk_ofBody _ |>.symm

theorem defect_mk_tap I «P» s :
    X «mk» I «P» defect F tapSeq s = (tapPort L I «X» s).inc «P» k id := by
  rw [← mk_tap s, defect_mk]
  exact Raw.naked_iso .. |>.inc «P» k id
section
variable {a b : ι → Plane}

theorem len_tapSeq a :
    (tapSeq a : Probe L I «X»).len =
      Asymptotic.mk «u» ν i I.dot F a i * Real.log w Nat.card «X» i := by
  rw [← ofBody_tap, len_ofBody _ <| valid_tap a]
  refine congrArg _ <| funext ν i J
  rw [Costs.drift_tap, drift_atom <| L.lab i]

theorem defect_tapSeq a b :
    (tapSeq a : Probe L I «X»).defect F tapSeq b =
      Asymptotic.mk «u» ν i I.width (ν r max (temp r F a i - temp r F b i) 0)
          * Real.log w Nat.card «X» i:= by
  rw [← mk_tap a, defect_mk_tap, Ctx.inc_tap]
  refine congrArg _ <| funext ν i J
  simp  [ Raw.naked]
  have hp := Body.taps_union F L.lab i {a i} {b i} (id : «X» i → «X» i)
  simp at hp
  rw [add_comm, ← hp, Costs.cost_atom _ _ _ <| Finset.insert_nonempty ..,
    Costs.drift_tap, drift_atom <| L.lab i, ← sub_mul, Sector.w_pair_sub,
    Sector.w_pair]
  simp

theorem tapSeq_mono (h : tail i «u» Local r I temp r F a i ≤ temp r F b i) :
    (tapSeq a : Probe L I «X») ≤ tapSeq b := by
  intro «W» x
  rw [World.has_tapSeq, World.has_tapSeq]
  exact ν «k» mk «k».1 «k».2.cool_on «k».1 h
end

theorem len_tap a :
    (tap a : Probe L I «X»).len =
      Asymptotic.mk «u» ν i I.dot a * Real.log w Nat.card «X» i := len_tapSeq _

theorem defect_tap a b :
    (tap a : Probe L I «X»).defect F tap b =
      Asymptotic.mk «u» ν i I.width (ν r max (temp r a - temp r b) 0) * Real.log w Nat.card «X» i :=
  defect_tapSeq ..

theorem tap_mono (h : Local r I temp r a ≤ temp r b) : (tap a : Probe L I «X») ≤ tap b :=
  tapSeq_mono <| .of_forall k h

@[simp] theorem len_tap_zero : (tap 0 : Probe L I «X»).len = 0 := by
  simp [len_tap]
  exact map_zero _
variable («P» : Probe L I «X»)
@[simp] theorem cap_zero : P.cap 0 = P.len := by simp [«cap»]

theorem exists_tapSeq_le : ∃ t : ι → ℝ, tapSeq (up <| t ·) ≤ «P» := by
  obtain ⟨«P»,rfl⟩ := mk_surjective «P»
  obtain ⟨t,ht⟩ := P.port I |>.exists_at
  use t, port_inc_eq_zero («P» := Raw.tap _).mp V Ctx.supplies_tap.mpr F ht.map _ inc

theorem exists_le_tapSeq : ∃ t : ι → ℝ, «P» ≤ tapSeq (up <| t ·) := by
  obtain ⟨«P»,rfl⟩ := mk_surjective «P»
  obtain ⟨t,ht⟩ := P.exists_high_var _
  use t, mk_le_mk («Q» := Raw.tap _).mpr fun _ _ _ _ _ hx hs => ht hx <| Ctx.supplies_tap.mp hs
end Probe
namespace World
omit [Q i Finite F «X» i] [Q i AddCommGroup F «X» i]

theorem assigns_shift_iff (hx : W.Assigns A x) : V W.shift a Assigns A x ↔ W.At (-a) x :=
  assigns_shift (s := Function.const _ a).trans <| and_iff_right hx.loc
end World

/-! ### Shift identities -/

variable {«P» «Q» : Probe L I «X»}
namespace Probe
open World

/-- Compare against a shifted probe in the shifted world. -/
theorem eq_shiftSeq (h : ∀ («W» : World L) (x : W.Val «X»),
    V W.shiftSeq s Has «P» x ↔ W.Has «Q» x) :
    «P» = Q.shiftSeq s := by
  apply ext
  intro «W» x
  obtain ⟨«W»,rfl⟩ := World.shiftSeq_surjective s «W»
  rw [has_shiftSeq,h]
section
variable {a  : ι → Plane}
section
variable («P» )

@[simp] theorem shiftSeq_zero : P.shiftSeq 0 = «P» := by
  obtain ⟨«P»,rfl⟩ := mk_surjective «P»
  rw [← mk_shift, Raw.shift_zero]

theorem shiftSeq_shiftSeq a b :
    V P.shiftSeq a shiftSeq b = P.shiftSeq B a b := by
  obtain ⟨«P»,rfl⟩ := mk_surjective «P»
  rw [← mk_shift, ← mk_shift, Raw.shift_shift, mk_shift]
end

theorem shiftSeq_tapSeq a b : (tapSeq a : Probe L I «X»).shiftSeq b = tapSeq B a b := by
  refine eq_shiftSeq J |>.symm
  simp_all [has_tapSeq,  World.shiftSeq_atSeq]

@[simp] theorem defect_shiftSeq («P» «Q» : Probe L I «X») a :
    V P.shiftSeq a defect F Q.shiftSeq a = P.defect «Q» := by
  obtain ⟨«P»,rfl⟩ := mk_surjective «P»
  obtain ⟨«Q»,rfl⟩ := mk_surjective «Q»
  rw [← mk_shift, ← mk_shift, defect_mk, defect_mk]
  exact Q.port I |>.inc_shift ..

@[simp] theorem shiftSeq_le_shiftSeq_iff : P.shiftSeq a ≤ Q.shiftSeq a ↔ «P» ≤ «Q» := by
  rw [← defect_eq_zero, defect_shiftSeq, defect_eq_zero]

theorem defect_sub_defect («P» «Q»: Probe L I «X»): P.defect «Q» - Q.defect «P» = P.len - Q.len:= by
  simp [defect, sup_comm]
end
section
variable («P» )
@[simp] theorem shift_zero : P.shift 0 = «P» := shiftSeq_zero «P»

theorem shift_shift a b : V P.shift a shift b = P.shift B a b :=
  shiftSeq_shiftSeq ..
theorem shift_tap a b : (tap a : Probe L I «X»).shift b = tap B a b := shiftSeq_tapSeq ..

theorem len_shift a :
    V P.shift a len = P.len + (tap a : Probe L I «X»).len := by
  rw [← zero_add a, ← shift_tap,  ← sub_eq_iff_eq_add, ← defect_sub_defect]
  simp  [shift,  defect_sub_defect]
end
variable («P» «Q» )

@[simp] theorem defect_shift a :
    V P.shift a defect F Q.shift a = P.defect «Q» := defect_shiftSeq ..

variable {«P» «Q»} in
@[simp] theorem shift_le_shift_iff : P.shift a ≤ Q.shift a ↔ «P» ≤ «Q» := shiftSeq_le_shiftSeq_iff

theorem shift_sup a : («P» ⊔ «Q»).shift a = P.shift a ⊔ Q.shift a := by
  refine eq_shiftSeq  J |>.symm
  simp_all [shift,  has_shiftSeq]

theorem shift_inf a : («P» ⊓ «Q»).shift a = P.shift a ⊓ Q.shift a := by
  refine eq_shiftSeq  J |>.symm
  simp_all [shift, has_inf, has_shiftSeq]
end Probe

/-! ### Displacement -/

/-- Data at one index suffice for this pointwise representative of defect. -/
def Raw.defectAt (I : Sector) («P» «Q» : Raw L «X») (i : ι)  :=
  let A := Env.atom I _ |>.prod <| Q.B i
  (V Q.b i comap Prod.fst + V P.b i comap
    fun z : («X» i × Q.Y i) × P.Y i => (z.1.1,z.2)).cost w A.prod P.B i -
    V Q.b i cost A - (P.b i |>.comap ν y (0,y)).cost F P.B i
namespace Probe
theorem defect_eq_mk I («P» «Q» : Raw L «X») :
    X «mk» I «P» defect G «mk» I «Q» = Asymptotic.mk «u» W Raw.defectAt I «P» «Q» := by
  rw [defect_mk, Ctx.inc]
  rfl

theorem displacement_le («P» «Q» : Probe L I «X») s :
    V P.shiftSeq s defect «P» ≤ V Q.shiftSeq s defect «Q» := by
  let v (t : ι → ℝ) := ν i t i • s i
  let «F» t := V P.shiftSeq F v t defect «P» - V Q.shiftSeq F v t defect «Q»
  have h₀ : «F» 0 = 0
  simp [«F», v, ← Pi.zero_def]
  suffices «F» 1 ≤ «F» 0 by simpa [«F», v, ← Pi.zero_def]
  apply ray_bound _ _ _ zero_le_one
  unfold «F»
  obtain ⟨«P»,rfl⟩ := mk_surjective «P»
  obtain ⟨«Q»,rfl⟩ := mk_surjective «Q»
  use μ i r Raw.defectAt I (P.shift <| v k r) «P» i -
                     Raw.defectAt I (Q.shift <| v k r) «Q» i
  intro
  rw [← mk_shift, ← mk_shift, defect_eq_mk, defect_eq_mk]
  rfl
  intro t _
  rw [h₀, zero_add]
  unfold «F»
  rw [sub_add_sub_comm,(funext k add_smul .. : v B t t = v t + v t)]
  refine sub_le_sub (by
    rw [← zero_add <| V P.shiftSeq B F v t F v t defect «P», ← defect_self «P»]
    obtain ⟨«P»,rfl⟩ := mk_surjective «P»
    simp only [← mk_shift, defect_mk, Ctx.inc, Raw.seed_shift, sub_add_sub_comm]
    refine sub_le_sub G sub_le_sub J le_rfl (Ctx.price_shift_double ..).ge
    refine Ctx.price_mid _ _ _ rfl rfl <| .of_forall ν 
    exact Body.Slide.refl _ |>.add <| slide_mid_shift .. |>.comap _)
    <| defect_triangle _ w Q.shiftSeq v t _ |>.trans J
  rw [← shiftSeq_shiftSeq, defect_shiftSeq]
  use P.defect «Q» + Q.defect «P», .of_forall ν t J
  rw [sub_le_iff_le_add, add_right_comm, add_assoc]
  refine defect_triangle _ _ _ |>.trans
    <| add_le_add (defect_shiftSeq ..).le <| defect_triangle _ _ _
variable («P» )

theorem shiftSeq_mono {a b }
    (h : tail i «u» Local r I temp r F a i ≤ temp r F b i) : P.shiftSeq a ≤ P.shiftSeq b := by
  have hd := displacement_le F P.shiftSeq b F tapSeq b <| a-b
  rw [shiftSeq_shiftSeq, shiftSeq_tapSeq, add_sub_cancel, defect_eq_zero.mpr <| tapSeq_mono h] at hd
  exact defect_eq_zero.mp <| hd.antisymm <| defect_nonneg _ _

theorem shift_mono (h : Local r I temp r a ≤ temp r b) : P.shift a ≤ P.shift b :=
  P.shiftSeq_mono <| .of_forall k h
end Probe

/-! ### Completeness -/

/-- Make a diagonal choice respecting countably many eventual truths. -/
theorem diagonal (hu : ∃ n : ι → ℕ, Tendsto n «u» atTop)
    {D : Type} [Countable D] [Nonempty D] (p : D → ℕ → ι → Prop)
    (h : Q d tail «k» atTop tail i «u» p d «k» i) : ∃ «k» : ι → ℕ,Q d tail i «u» p d F «k» i i := by
  obtain ⟨n,hn⟩ := hu
  obtain ⟨d,hd⟩ := exists_surjective_nat D
  choose «k» hk using ν m (show tail «k» atTop tail i «u» ∀ j : Fin m, p F d j «k» i from
      by simp only [eventually_all]; exact k h _).exists
  let q i m := ∀ j : Fin m, p F d j F «k» m i
  let m i := Nat.findGreatest F q i <| n i
  use «k» ∘ m
  intro d'
  obtain ⟨j,rfl⟩ := hd d'
  filter_upwards [hk _, hn.eventually <| eventually_ge_atTop _] with i hi hni
  exact (show q .. from Nat.findGreatest_spec hni hi) mk j Nat.le_findGreatest hni hi

theorem Probe.exists_limit (hu : ∃ n : ι → ℕ, Tendsto n «u» atTop) («F» : ℕ → Probe L I «X»)
    (h : Q ε OVal ε → E N ∀ m ≥ N, ∀ n ≥ N, V «F» m defect F «F» n ≤ Asymptotic.const «u» ε) :
    E «P» Q ε OVal ε → tail n atTop V «F» n Close «P» <| Asymptotic.const «u» ε := by
  let «G» n := «F» n |>.rep
  choose N hN using h
  have hpair {ε } he {m «k» } (hm : N .. ≤ m) (hk : N .. ≤ «k»)  := by
    have hh : X «mk» I F «G» m defect G «mk» I F «G» «k» ≤ Asymptotic.const «u» ε
    simpa [«G»] using hN ε he m hm «k» hk
    rw [defect_eq_mk] at hh
    exact Asymptotic.mk_le.mp hh ε he
  let p (z : ℚ × ℕ) «k» i :=
    Q hq Good («G» «k» |>.b i) z.1 ∧
      (N z.1 hq ≤ z.2 →
        Raw.defectAt I F «G» z.2 F «G» «k» i ≤ z.1 + z.1 ∧
        Raw.defectAt I F «G» «k» F «G» z.2 i ≤ z.1 + z.1)
  obtain ⟨«k»,hk⟩ := diagonal hu p <| by
    intro
    simp only [p, eventually_all, eventually_and]
    intro hq
    use .of_forall ν «k» «G» «k» |>.valid _ hq, ν hm ⟨eventually_ge_atTop _ |>.mono k hpair hq hm,
       eventually_ge_atTop _ |>.mono μ _ h hpair hq h hm⟩
  use «mk» I {
    Y i := «G» _ |>.Y i
    «B» i := «G» _ |>.«B» i
    addB i := «G» _ |>.addB i
    b i := «G» _ |>.b i
    valid := by
      intro ε hε
      obtain ⟨q,hq,hqe⟩ := exists_rat_btwn hε
      exact hk (q,0) |>.mono μ _ hi ((μ h «k» .«mk» h.sep h.taps <| h.shear.mono
                                          «k») ((hi hq).1) hqe.le)
  }
  intro ε hε
  obtain ⟨q,hq,hqe⟩ := exists_rat_btwn <| half_pos hε
  have h2 : q + q ≤ ε
  linarith
  filter_upwards [eventually_ge_atTop <| N q hq] with m hm
  rw [← (mk_rep _ : «mk» .. = «F» m), Close, defect_eq_mk, defect_eq_mk]
  have hb := hk (q,m)
  use Asymptotic.mk_mono <| hb.mono μ _ hi (hi hq |>.2 hm).1.trans h2, Asymptotic.mk_mono <|
    hb.mono μ _ hi (hi hq |>.2 hm).2.trans h2
end
section

variable {ι «u»} {L : Series «u»} {«W» : World L}
  {«X» Y : ι → Type}
  {I «J» K a b c s t x y} [Q i Finite F «X» i] [Q i AddCommGroup F «X» i]
  [Q i Finite F Y i] [Q i AddCommGroup F Y i]
namespace Probe
open World
variable {«P» «Q»  : Probe L I «X»}
variable (f : Q i «X» i →+ Y i) («F» «G» : Probe L I Y)
theorem tap_le_pull a : tap a ≤ F.pull a f := le_iff.mpr names _ _ h has_pull.mp h |>.1

theorem pull_tap a : (tap a : Probe L I Y).pull a f = tap a := by
  apply le_antisymm _ <| tap_le_pull f _ a
  intro «W» x hx
  obtain ⟨ht,ha⟩ := has_tap.mp hx
  exact has_pull.mpr mk hx has_tap.mpr mk F ht.map _ ha.map _

theorem pull_sup a : («F» ⊔ «G»).pull a f = F.pull a f ⊔ G.pull a f := by
  apply ext
  intro _ _
  rw [has_pull,has_sup,has_sup,has_pull,has_pull, and_and_and_comm, and_self]

theorem pull_mono {«F» «G» : Probe L I Y} : «F» ≤ «G» → F.pull a f ≤ G.pull a f := by
  intro h
  rw [← sup_eq_right, ← pull_sup, sup_eq_right.mpr h]

theorem shift_pull a b : X F.pull a f shift b = V F.shift b pull B a b f := by
  refine eq_shiftSeq J |>.symm
  intro «W» x
  change (W.shift b).Has .. ↔ _
  rw [has_pull, ← shift_tap, has_shift, has_shift, has_pull]

theorem pull_raise (h : Local r I temp r a ≤ temp r b) : F.pull b f = F.pull a f ⊔ tap b := by
  apply ext
  intro _ _
  rw [has_pull,has_sup,has_pull]
  use ν «k» ⟨mk w «k».1.mono tap_mono h «k».2,«k».1⟩, ν «k» mk «k».2 «k».1.2

theorem has_pull_send :
    W.Has G F.pull a f x ↔
      W.Has (tap a : Probe L I «X») x ∧ W.Has «F» G W.send f x := has_pull

theorem has_transfer_send :
    W.Has G F.transfer f «P» y ↔
      E x W.Has «P» x ∧ W.Has «F» C y G W.send f x := has_transfer

theorem transfer_le «P»: F.transfer f «P»
    ≤ «F»:= names _ _ hx has_transfer_send .. |>.mpr receipt 0 has_zero by simpa
section
variable (h : tap a ≤ «P»)
include h

theorem len_transfer : X F.transfer f «P» len = F.len - X F.pull a f defect «P» := by
  rw [transfer, defect, (by
    apply ext
    intro «W» x
    rw [has_sup, has_pull_send, has_ask le_rfl]
    use ν «k» mk «k».2 «k».1.2,ν «k» ⟨mk F «k».1.mono h «k».2,«k».1⟩: F.pull .. ⊔ «P»
        = P.ask «F» f),
      sub_sub_eq_add_sub, eq_sub_iff_add_eq, add_comm, len_ask_add_tr _ _ _ le_rfl, add_comm]

theorem pull_transfer : X F.transfer f «P» pull a f = «P» ⊓ F.pull a f := by
  apply ext
  intro «W» x
  rw [has_pull_send, has_transfer_send, has_inf]
  constructor
  rintro ⟨hx,z,hz,hf⟩
  use z, hz
  rw [has_pull_send, map_sub]
  use hx.sub <| hz.mono h
  rintro ⟨z,hz,hg⟩
  rw [has_pull_send,map_sub] at hg
  exact ⟨by simpa using hg.1.add <| hz.mono h, z, hz, hg.2⟩

theorem le_transfer_iff : «G» ≤ F.transfer f «P» ↔ «G» ≤ «F» ∧ G.pull a f ≤ «P» := by
  constructor
  intro «k»
  use k.trans <| transfer_le f «F» «P», pull_mono f «k» |>.trans J
  exact pull_transfer f «F» h ▸ inf_le_left
  rintro ⟨h₁,h₂⟩
  intro «W» y
  rw [has_transfer_send]
  rintro ⟨x,hx,hy⟩
  have «k» := hx.mono h₂
  rw [has_pull_send] at «k»
  simpa using hy.mono h₁ |>.add «k».2
end

theorem exists_pull_interval: «F» ≤ «G» → F.pull a f ≤ «P» → «P» ≤ G.pull a f → E H «F» ≤ H ∧ H
    ≤ «G»
    ∧ H.pull a f = «P» :=
  by
  intro h hp hq
  have ht := tap_le_pull f «F» a |>.trans hp
  use G.transfer f «P», le_transfer_iff f «G» «F» ht |>.mpr mk h hp, transfer_le f «G» «P»
  rw [pull_transfer f «G» ht, inf_eq_left.mpr hq]

theorem defect_pull_le a : X F.pull a f defect G G.pull a f ≤ F.defect «G» := by
  have ht := tap_le_pull f «G» a
  have «k» := len_mono <| le_transfer_iff f «F» _ ht |>.mpr mk inf_le_left pull_mono f inf_le_right
  rw [len_transfer f «F» ht, le_sub_comm] at «k»
  rwa [defect_eq_sub_inf «F» «G»]
section
variable (h : tap a ≤ «F»)
include h

theorem cap_pull_le : X F.pull a f «cap» a ≤ F.cap a := by
  rw [← defect_tap_right <| tap_le_pull f «F» a, ← defect_tap_right h, ← pull_tap  f a]
  exact defect_pull_le _ _ _ _

theorem cap_pull_of_surjective (hf : tail i «u» Function.Surjective <| f i) :
    X F.pull a f «cap» a = F.cap a := by
  have «k» := len_transfer f «F» (a := a) le_rfl
  rw [(by
    apply le_antisymm _ <| le_transfer_iff f «F» _ le_rfl |>.mpr mk h pull_tap .. |>.le
    intro «W» y hy
    rw [has_transfer]
    let g := (Function.invFun <| f ·)
    obtain ⟨ht,ha⟩ := has_tap.mp hy
    refine receipt _ (has_tap.mpr mk F ht.map g ha.map g) has_zero.congr J
    filter_upwards [hf] with i hi
    funext
    rw [Function.rightInverse_invFun hi, sub_self]
    rfl : ), defect_tap_right <| tap_le_pull f «F» a] at «k»
  change _ = F.len - V tap a len
  rw [«k», sub_sub_cancel]
end

theorem defect_pull_interval (h : X G.pull a f len - X F.pull a f len = G.len - F.len)
    {U «V»}: «F» ≤ U → U ≤ «G» → «F» ≤ «V» → «V» ≤ «G» → X U.pull a f defect G V.pull a f
        = U.defect «V»:= by
  intro hu₀ hu₁ hv₀ hv₁
  have constant {«T»} (h₀ : «F» ≤ «T») h₁  :
      X T.pull a f len - T.len = X F.pull a f len - F.len
  have lo := defect_pull_le f «T» «F» a
  have hi := defect_pull_le f «G» «T» a
  rw [defect_of_ge <| pull_mono f h₀, defect_of_ge h₀] at lo
  rw [defect_of_ge <| pull_mono f h₁, defect_of_ge h₁] at hi
  grind
  rw [defect, ← pull_sup, defect]
  have := constant F hu₀.trans le_sup_left <| sup_le hu₁ hv₁
  grind
/-! ### Restriction to a subsector -/
section
variable («P» )
@[simp] theorem res_self : P.res I = «P» := mk_rep «P»

theorem res_res (h : «J» ≤ I) («k» : K ≤ «J») : V P.res «J» res K = P.res K := by
  apply ext
  intro _ _
  rw [has_res «k», has_res h, has_res <| k.trans h]
  use ν x mk x.1 x.2.2, ν x receipt x.1 F x.1.mono «k» x.2
end

theorem res_mono : «J» ≤ I → «P» ≤ «Q» → P.res «J» ≤ Q.res «J» := by
  intro h hle «W» x
  rw [has_res h, has_res h]
  exact ν hx mk hx.1 hx.2.mono hle

theorem res_tapSeq s (h : «J» ≤ I) : (tapSeq s : Probe L I «X»).res «J» = tapSeq s :=
  mk_res _ h |>.symm
theorem res_tap a : «J» ≤ I → (tap a : Probe L I «X»).res «J» = tap a := res_tapSeq _
section
variable («P» «Q» ) (h : «J» ≤ I)
include h

theorem defect_res_le :
    V P.res «J» defect F Q.res «J» ≤ P.defect «Q» := by
  obtain ⟨«P»,rfl⟩ := mk_surjective «P»
  obtain ⟨«Q»,rfl⟩ := mk_surjective «Q»
  rw [← mk_res _ h, ← mk_res _ h, defect_mk]
  exact Ctx.inc_le_defect (Q.typed_port «J» |>.mono μ _ ht ht.mono h) <| Q.supplies_port «J»

theorem res_sup : («P» ⊔ «Q»).res «J» = P.res «J» ⊔ Q.res «J» := by
  apply ext
  intro «W» x
  rw [has_res h, has_sup, has_sup, has_res h, has_res h]
  tauto
end
section
variable («P» )

theorem res_shiftSeq s : «J» ≤ I → V P.shiftSeq s res «J» = V P.res «J» shiftSeq s := by
  intro h
  obtain ⟨«P»,rfl⟩ := mk_surjective «P»
  rw [← mk_shift, ← mk_res _ h, ← mk_res _ h, mk_shift]

theorem res_shift a : «J» ≤ I → V P.shift a res «J» = V P.res «J» shift a :=
  res_shiftSeq «P» _

theorem res_ask («Q» : Probe L I Y) f : «J» ≤ I → X P.ask «Q» f res «J» = V P.res «J» ask
    F Q.res «J» f :=
  by
  intro h
  apply ext
  intro «W» x
  rw [has_res h, has_ask le_rfl, has_ask le_rfl, has_res h, has_res h]
  use ν h ⟨mk h.1 h.2.1, h.1.send _, h.2.2⟩, ν h receipt h.1.1 h.1.2 h.2.2
end

theorem res_pull («Q» : Probe L I Y) a (f : Q i «X» i →+ Y i) : «J» ≤ I → X Q.pull a f res «J» =
    V Q.res «J» pull a f :=
  by
  intro h
  simp [pull, res_ask _ _ _ h, res_tap _ h]

/-! ### Additivity on sectors -/

open MeasureTheory Topology

/-- Use the separator to charge the J-cost and K-cost to successive stages. -/
theorem add_defect_le: «P» ≤ «Q» → I.Split «J» K → V Q.res «J» defect F P.res «J» + V Q.res K defect
    F P.res K ≤ Q.defect «P» :=
  by
  have auxLemma («P» «Q»: Probe L I «X») h  ε : OVal ε → E s V P.res «J» shiftSeq s
    ≤ P.res «J» ∧
      V Q.res K defect (P.res K |>.shiftSeq s) ≤ Asymptotic.const «u» ε
  have auxLemma (h : I.Split «J» K) p q «M» ε hε  :
    E a (Local r «J» temp r a ≤ 0) ∧
      K.width (ν r max C q B p G temp r a 0) * «M» ≤ ε
  let a (n : ℕ)  := T n ℝ • !₂[1,-K.lo]
  have ht n r : temp r F a n = n * C r K.lo
  rw [temp_smul]
  simp [temp, sub_eq_add_neg]
  let f n r := max C q B p G temp r F a n 0
  obtain ⟨n,hn⟩ := ((by
    rw [← integral_zero ..]
    apply tendsto_integral_of_dominated_convergence (k max C q p 0) (ν n show
      Continuous _ by fun_prop |>.aestronglyMeasurable) <| integrable_const _
    intro n
    filter_upwards [ae_restrict_mem K.measurableSet] with r hr
    rw [Real.norm_of_nonneg <| le_max_right .., ht]
    have hb : Z n * C r K.lo :=
      mul_nonneg F Nat.cast_nonneg _ <| sub_nonneg.mpr hr.1
    apply max_le_max _ le_rfl
    linarith
    filter_upwards [ae_restrict_mem K.measurableSet, ae_restrict_of_ae (by simp [ae_iff] : ∀ᵐ r
      ∂slopeVol, r ≠ K.lo)] with r hr ne
    apply tendsto_const_nhds.congr'
    filter_upwards [w V tendsto_natCast_atTop_atTop.atTop_mul_const F sub_pos.mpr G lt_of_le_of_ne
        hr.1 ne.symm eventually eventually_ge_atTop C q p]

    grind : Tendsto (K.width <| f ·) atTop <| 𝓝 0).mul_const «M» |>.eventually <| ge_mem_nhds
      <| by simpa ).exists
  refine ⟨_, μ r hr J,hn⟩
  rw [ht]
  exact mul_nonpos_of_nonneg_of_nonpos F Nat.cast_nonneg _ <| sub_nonpos.mpr <| hr.2.trans h.2.1.le
  intro hε
  obtain ⟨p,hp⟩ := P.res K |>.exists_tapSeq_le
  obtain ⟨q,hq⟩ := Q.res K |>.exists_le_tapSeq
  choose s hs hd using ν i auxLemma h _ _ _ ε hε
  refine receipt s J X defect_mono hq F shiftSeq_le_shiftSeq_iff.mpr hp trans J
  apply le_trans _ V shiftSeq_zero _ le
  exact shiftSeq_mono _ <| .of_forall names i r hr by simpa using hs i r hr
  rw [shiftSeq_tapSeq, defect_tapSeq]
  apply Asymptotic.monotone_mk
  intro i
  simpa using hd i
  intro hle h
  apply Asymptotic.le_of_forall_le_add_const
  intro ε hε
  obtain ⟨s,hj,hk⟩ := auxLemma «P» «Q» h ε hε
  let localVal := Q.shiftSeq s
  rw [(by
    have h : localVal.defect «Q» = V P.shiftSeq s defect «P» :=
      le_antisymm W displacement_le _ _ _ <| displacement_le _ _ _
    unfold defect at *
    rw [sup_left_comm «Q», sup_eq_left.mpr hle, sup_left_comm _,
      sup_eq_left.mpr <| shiftSeq_le_shiftSeq_iff.mpr hle,
      sup_comm .., sup_comm «Q» <| localVal]
    linear_combination (norm := abel) -h : Q.defect «P» = Q.defect (P.shiftSeq s ⊔ «P») +
      localVal.defect («Q» ⊔ P.shiftSeq s)), add_assoc]
  apply add_le_add
  simpa  [res_sup _ _ h.left_le, res_shiftSeq _ _ h.left_le, sup_eq_right.mpr hj]
    using defect_res_le «Q» (P.shiftSeq s ⊔ «P») h.left_le
  apply le_trans _ <| add_le_add W defect_res_le _ _ h.right_le hk
  rw [← defect_shiftSeq .., res_sup _ _ h.right_le,
    res_shiftSeq _ _ h.right_le, res_shiftSeq _ _ h.right_le]
  apply le_trans <| defect_triangle _ _ _
  rw [defect_of_ge le_sup_right]
  rfl

theorem len_split («P»: Probe L I «X»): I.Split «J» K → P.len = V P.res «J» len + V P.res K len:= by
  intro h
  let d («Q» : Probe L I «X») := Q.len - B V Q.res «J» len V Q.res K len
  have hm : Monotone d
  intro «P» «Q» hle
  unfold d
  have hadd := add_defect_le hle h
  rw [defect_of_ge hle, defect_of_ge <| res_mono h.left_le hle,
    defect_of_ge <| res_mono h.right_le hle] at hadd
  linear_combination (norm := (abel_nf; rfl)) hadd
  have hz s : d F tapSeq s = 0
  rw [sub_eq_zero, res_tapSeq _ h.left_le, res_tapSeq _ h.right_le]
  simp only [len_tapSeq,  Asymptotic.mk_add, h.dot, add_mul]
  obtain ⟨s,hs⟩ := P.exists_tapSeq_le
  obtain ⟨t,ht⟩ := P.exists_le_tapSeq
  exact sub_eq_zero.mp <| le_antisymm (hm ht |>.trans V hz _ le) <| hz _ |>.ge.trans <| hm hs

def len_bisect («P» : Probe L I «X») (h : I.Bisect «J» K) :=
  h.elim F len_split _ ν s len_split «P» s |>.trans <| add_comm ..

theorem defect_partition («P» «Q» : Probe L I «X») {p } (h : I.Partition p) :
    P.defect «Q» = ∑ «J» ∈ p, V P.res «J» defect F Q.res «J» := by
  have auxLemma («P» : Probe L I «X»)  (h : I.Partition p) :
    P.len = ∑ «J» ∈ p, V P.res «J» len
  obtain ⟨«P»,rfl⟩ := mk_surjective «P»
  exact (h.sum («mk» · «P» |>.len)
    fun _ _ _ s => by rw [len_split _ s,  mk_res _ s.left_le,  mk_res _ s.right_le]).trans
      <| Finset.sum_congr rfl μ _ hj by rw [ mk_res _ <| h.le hj]
  rw [defect, auxLemma _ h, auxLemma «Q» h, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro _ hj
  rw [res_sup _ _ <| h.le hj]
  rfl

theorem le_partition {p } (h : I.Partition p) :
    «P» ≤ «Q» ↔ Local «J» p P.res «J» ≤ Q.res «J» := by
  simp  [← defect_eq_zero]
  rw [defect_partition _ _ h]
  exact Finset.sum_eq_zero_iff_of_nonneg μ _ _ defect_nonneg _ _

theorem le_split (h : I.Split «J» K) : «P» ≤ «Q» ↔ P.res «J» ≤ Q.res «J» ∧ P.res K ≤ Q.res K := by
  rw [le_partition h.bisect.pair]
  simp
section
variable (h : «J» ≤ I)
include h

/-- If identical outside J, the defect is all in J. -/
theorem defect_local (hout : ∀ K ≤ I, J.Apart K → P.res K ≤ Q.res K) :
    P.defect «Q» = V P.res «J» defect F Q.res «J» := by
  induction h using Sector.subsector_induction with
  | self => simp
  | @split I I' K s h _ ih =>
    rw [defect_partition _ _ s.pair, Finset.sum_pair s.apart.ne,
      defect_eq_zero.mpr <| hout K s.right_le <| s.apart.mono h le_rfl, add_zero, ih,
      res_res _ s.left_le h, res_res _ s.left_le h]
    intro U hu ha
    simpa [res_res _ s.left_le hu] using hout U F hu.trans s.left_le ha

/-- Test on a subsector and its exterior. -/
theorem le_of_res (h₁ : P.res «J» ≤ Q.res «J»)
    (h₂ : ∀ K ≤ I, J.Apart K → P.res K ≤ Q.res K) : «P» ≤ «Q» := by
  rwa [← defect_eq_zero, defect_local h h₂, defect_eq_zero]

def eq_of_res (h₁ : P.res «J» = Q.res «J»)
    (h₂ : ∀ K ≤ I, J.Apart K → P.res K = Q.res K) := le_antisymm
    (le_of_res h h₁.le names K «k» a h₂ K «k» a |>.le)
    <| le_of_res h h₁.ge names K «k» a h₂ K «k» a |>.ge
end

/-! ### Splicing -/

theorem res_patch «P» («Q»: Probe L I «X») : «J» ≤ I → V P.patch «Q» res «J» = «P» ⊓ Q.res «J» := by
  intro h
  apply ext
  intro «W» x
  rw [has_res h, has_patch h, has_inf]
  simp only [has_res h]
  constructor
  exact ν ⟨ht,y,hp,hq⟩  ⟨y,hp,ht.sub hp.typed,hq⟩
  exact ν ⟨y,hp,ht,hq⟩  ⟨by simpa using ht.add hp.typed, y,hp,hq⟩
variable («P» : Probe L «J» «X»)

theorem res_patch_bisect («Q» : Probe L I «X») : I.Bisect «J» K → V P.patch «Q» res K
    = Q.res K :=
  by
  intro h
  apply eq_of_len <| res_mono h.right_le names _ _ hx has_patch h.left_le |>.mpr receipt 0
      has_zero by
    simpa
  have add := len_ask_add_tr «P» «Q» (k .id _) h.left_le
  rw [(by
    apply ext
    intro «W» x
    rw [has_ask_id h.left_le, has_sup, has_res h.left_le]
    use ν hx receipt hx.1 hx.1.typed hx.2, ν hx ⟨hx.1,hx.2.2⟩ : P.ask .. = «P» ⊔ Q.res «J»), ←
      patch, len_bisect _ h, len_bisect «Q» h, res_patch _ _ h.left_le] at add
  linear_combination (norm := abel) add - len_sup_add_len_inf «P» _

theorem splice «P» «Q»: I.Bisect «J» K → ∃ «R» : Probe L I «X»,R.res «J» = «P» ∧ R.res K = «Q» := by
  intro h
  obtain ⟨«P»,rfl⟩ := mk_surjective «P»
  obtain ⟨«Q»,rfl⟩ := mk_surjective «Q»
  rw [mk_res _ h.left_le, mk_res _ h.right_le]
  let «P» := «mk» I «P»
  let «Q» := «mk» I «Q»
  use P.res «J» |>.patch <| Q.res K |>.patch <| «P» ⊔ «Q»
  constructor
  rw [res_patch _ _ h.left_le, res_patch_bisect _ _ h.symm]
  exact inf_eq_left.mpr <| res_mono h.left_le le_sup_left
  rw [res_patch_bisect _ _ h, res_patch _ _ h.right_le]
  exact inf_eq_left.mpr <| res_mono h.right_le le_sup_right

/-- Surgery on an arbitrary subsector. -/
theorem surgery «P» («Q»: Probe L I «X»): «J» ≤ I → ∃ «R»: Probe L I «X»,R.res «J» = «P» ∧ ∀ K
    ≤ I,J.Apart K →
    R.res K = Q.res K :=
  by
  intro h
  induction h using Sector.subsector_induction with
  | self => use «P», res_self _, names _ «k» ha ha.symm.not_le «k» |>.elim
  | @split I I' K s h he ih =>
    obtain ⟨«R»,rj,rk⟩ := ih _
    obtain ⟨«S»,si,sk⟩ := splice «R» _ s
    use «S»
    constructor
    rw [← res_res _ s.left_le h, si, rj]
    intro U hu ha
    rcases he U hu ha with hu' | hu'
    rw [← res_res _ s.left_le hu', si, rk _ hu' ha, res_res _ s.left_le hu']
    rw [← res_res _ s.right_le hu', sk, res_res _ s.right_le hu']

theorem res_inf («P» «Q»: Probe L I «X»): «J» ≤ I → («P» ⊓ «Q»).res «J» = P.res «J» ⊓ Q.res «J»:= by
  intro h
  apply le_antisymm <| le_inf G res_mono h inf_le_left <| res_mono h inf_le_right
  obtain ⟨«R»,rj,rk⟩ := surgery (P.res «J» ⊓ Q.res «J») _ h
  exact rj ▸ res_mono h (le_inf
    (le_of_res h F rj.le.trans inf_le_left names K «k» ha rk K «k» ha |>.le.trans
        <| res_mono «k» inf_le_left)
    <| le_of_res h F rj.le.trans inf_le_right names K «k» ha rk K «k» ha |>.le.trans
        <| res_mono «k» inf_le_right)

/-! ### Focus on a subsector -/

def focus I a   :=
  if h : «J» ≤ I then surgery «P» F tap a h|>.choose else tap a

theorem res_focus a : «J» ≤ I → X P.focus I a res «J» = «P» := by
  intro h
  rw [focus, dite_eq_left h]
  exact surgery «P» _ h|>.choose_spec.1

theorem res_focus_apart a : «J» ≤ I → K ≤ I → J.Apart K → X P.focus I a res K
    = tap a :=
  by
  intro h «k» hk
  rw [focus, dite_eq_left h]
  exact surgery «P» _ h|>.choose_spec.2 K «k» hk |>.trans <| res_tap _ «k»

@[simp] theorem focus_self («P» : Probe L I «X») a : P.focus I a = «P» :=
  res_self _ |>.symm.trans <| res_focus _ _ le_rfl

theorem eq_focus {«P» } (h : «J» ≤ I)
    (hj : Q.res «J» = «P») (hk : ∀ K ≤ I, J.Apart K → Q.res K = tap a) : «Q» = P.focus I a :=
  eq_of_res h F hj.trans (res_focus _ _ h).symm names K «k» ha hk K «k» ha |>.trans
      (res_focus_apart _ _ h «k» ha).symm

theorem focus_focus («P»: Probe L K «X») a: K ≤ «J» → «J» ≤ I → X P.focus «J» a focus I a
    = P.focus I a :=
  by
  intro «k» h
  symm
  apply eq_focus h
  exact eq_focus «k» (res_res _ h «k» |>.trans <| res_focus _ _
      <| k.trans h) names _ l ha res_res _ h l |>.trans
      <| res_focus_apart _ _ F k.trans h F l.trans h ha
  exact names _ l ha res_focus_apart _ _ F k.trans h l <| ha.mono «k» le_rfl

theorem defect_focus («P» «Q» : Probe L «J» «X») a : «J» ≤ I → X P.focus I a defect G Q.focus I a
    = P.defect «Q» :=
  by
  intro h
  rw [defect_local h, res_focus _ _ h, res_focus _ _ h]
  intro K «k» ha
  rw [res_focus_apart _ _ h «k» ha, res_focus_apart _ _ h «k» ha]

theorem focus_mono {«P» «Q»: Probe L «J» «X»}: «J» ≤ I → «P» ≤ «Q» → P.focus I a ≤ Q.focus I a := by
  intro h hle
  rwa [← defect_eq_zero, defect_focus _ _ _ h, defect_eq_zero]

theorem focus_le_iff {«P» } (h : «J» ≤ I) (hq : tap a ≤ «Q») :
    P.focus I a ≤ «Q» ↔ «P» ≤ Q.res «J» :=
  by
  use ν hp res_focus _ _ h |>.ge.trans <| res_mono h hp
  intro hp
  apply le_of_res h <| res_focus _ _ h |>.le.trans hp
  intro _ «k» ha
  rw [res_focus_apart _ _ h «k» ha, ← res_tap _ «k»]
  exact res_mono «k» hq

theorem focus_tap a (h : «J» ≤ I) : (tap a : Probe L «J» «X»).focus I a = tap a :=
  (eq_focus h G res_tap _ h names _ «k» _ res_tap _ «k»).symm
variable («P» : Probe L «J» «X»)

theorem cap_focus a : «J» ≤ I → X P.focus I a «cap» a = P.cap a := by
  intro h
  rw [«cap», ← focus_tap _ h, ← defect_sub_defect, defect_focus _ _ _ h,
    defect_focus _ _ _ h, defect_sub_defect]
  rfl

theorem focus_sup («P» «Q»: Probe L «J» «X») a: «J» ≤ I → («P» ⊔ «Q»).focus I a
    = P.focus I a ⊔ Q.focus I a :=
  by
  intro h
  symm
  apply eq_focus h
  rw [res_sup _ _ h, res_focus _ _ h, res_focus _ _ h]
  intro K «k» ha
  rw [res_sup _ _ «k», res_focus_apart _ _ h «k» ha, res_focus_apart _ _ h «k» ha, sup_idem]

theorem shift_focus a b : «J» ≤ I → X P.focus I a shift b = V P.shift b focus I
    B a b :=
  by
  intro h
  apply eq_focus h
  rw [res_shift _ _ h, res_focus _ _ h]
  intro K «k» ha
  rw [res_shift _ _ «k», res_focus_apart _ _ h «k» ha, shift_tap]

theorem pull_focus («Q»: Probe L «J» Y) a (f: Q i «X» i →+ Y i) : «J» ≤ I → X Q.focus I a pull a f =
    X Q.pull a f focus I a :=
  by
  intro h
  apply eq_focus h
  rw [res_pull _ _ _ h, res_focus _ _ h]
  intro K «k» ha
  rw [res_pull _ _ _ «k», res_focus_apart _ _ h «k» ha, pull_tap]

theorem focus_raise : «J» ≤ I → (Local r I temp r a ≤ temp r b) →
    P.focus I a ⊔ tap b = («P» ⊔ tap b).focus I b :=
  by
  intro h hab
  apply eq_focus h
  rw [res_sup _ _ h, res_focus _ _ h, res_tap _ h]
  intro K «k» ha
  rw [res_sup _ _ «k», res_focus_apart _ _ h «k» ha, res_tap _ «k»]
  exact sup_eq_right.mpr <| tap_mono μ r hr hab r <| «k» hr

/-! ## Masks -/

def mask «J» a b   := (tap b : Probe L «J» «X»).focus I a
@[simp] theorem mask_self a b : (mask I a b : Probe L I «X») = tap b := focus_self ..
theorem res_mask a b : «J» ≤ I → (mask «J» a b : Probe L I «X»).res «J» = tap b := res_focus _ _

theorem res_mask_apart a b: «J» ≤ I → K ≤ I → J.Apart K → (mask «J» a b: Probe L I «X»).res K
    = tap a :=
  res_focus_apart _ _
section
variable (h : «J» ≤ I)
include h

theorem mask_mono (hbc : Local r «J» temp r b ≤ temp r c) :
    (mask «J» a b : Probe L I «X») ≤ mask «J» a c := focus_mono h <| tap_mono hbc

theorem tap_le_mask (hab : Local r «J» temp r a ≤ temp r b) :
    (tap a: Probe L I «X») ≤ mask «J» a b:= focus_tap _ h |>.ge.trans <| focus_mono h
        <| tap_mono hab
end

theorem shift_mask a b c: «J» ≤ I → (mask «J» a b: Probe L I «X»).shift c
    = mask «J» B a c B b c:= by
  intro h
  rw [mask, mask, shift_focus _ _ _ h, shift_tap]
end Probe
/-! ### Testing masks -/
namespace World
open Probe

theorem Has.mask_map (hx : W.Has (Probe.mask «J» a b : Probe L I «X») x)
    (h : «J» ≤ I) (f : Q i «X» i →+ Y i) :
    W.Has (Probe.mask «J» a b : Probe L I Y) μ i «w» f i <| x i «w» := (has_ask le_rfl |>.mp <| (by
    apply eq_of_res h
    rw [res_ask _ _ _ h, res_mask _ _ h, res_mask _ _ h]
    exact pull_tap ..
    intro K «k» ha
    rw [res_ask _ _ _ «k», res_mask_apart _ _ h «k» ha, res_mask_apart _ _ h «k» ha]
    exact pull_tap .. : (mask ..).ask (mask «J» a b : Probe L ..) f = mask «J» a b).symm ▸ hx).2

theorem has_mask_of_injective (h : «J» ≤ I) (f : Q i «X» i →+ Y i)
    (hf : tail i «u» Function.Injective <| f i)
    (hx : W.Has (Probe.mask «J» a b : Probe L I Y) μ i «w» f i <| x i «w») :
    W.Has (Probe.mask «J» a b : Probe L I «X») x := by
  have ht  := hx.typed.of_factors <| hf.mono fun _ hi _ _ e => hi e
  obtain ⟨«P»,hp⟩ : E «P» W.Has «P» x
  obtain ⟨_,ha⟩ := ht.1.exists_at
  exact mk _ has_tapSeq.mpr mk ht ha
  -- Now test by asking for P and also for the masked image.
  have key {K} («Q» : Probe L K «X») c : tap c ≤ Q.ask _ f
  intro «W» z hz
  obtain ⟨hq,hc⟩ := has_ask le_rfl |>.mp hz
  exact has_tap.mpr mk hq.typed (has_tap.mp hc).2.of_factors <| hf.mono fun _ hi _ _ e => hi e
  exact (by
    apply le_of_res h
    simpa  [res_ask _ _ _ h, res_mask _ _ h] using key _ _
    intro K «k» ha
    simpa [res_ask _ _ _ «k»,res_mask_apart _ _ h «k» ha] using key _ _ : mask .. ≤ P.ask ..) _ _ <|
      has_ask le_rfl |>.mpr mk hp hx

theorem has_mask_pi {κ } [Finite κ] {«X» : κ → ι → Type}
    [R j i Finite <| «X» j i] [R j i AddCommGroup <| «X» j i]
    (h : «J» ≤ I) (x : W.Val ν i Q j «X» ..) :
    W.Has (Probe.mask «J» a b : Probe L I _) x ↔
      Q j W.Has (Probe.mask «J» a b : Probe L I <| «X» j) μ i «w» x i «w» j := by
  constructor
  · exact μ hx j hx.mask_map h k Pi.evalAddMonoidHom ..
  · intro hx
    let := Fintype.ofFinite κ
    have e : x = S j μ i «w» Pi.single j <| x i «w» j := by
      funext 
      rw [Finset.sum_apply, Finset.sum_apply, Finset.univ_sum_single]
    rw [e]
    exact has_sum μ j _ hx j |>.mask_map h ν i AddMonoidHom.single («X» · i) j
end World
end
section
variable {ι κ } («u» : Ultrafilter ι) {v } {L : ι → Series v}
  {«X» Y : ι → κ → Type} {A : R i j Env G «X» i j}

 
abbrev ProbeRequest.pack (p : Q i ProbeRequest F L i <| «X» i) :
    ProbeRequest G Series.pack «u» L ν z «X» z.1 z.2 :=
  ⟨_, Raw.pack «u» (p · |>.«P»), ν z p z.1 |>.f z.2⟩
namespace Ctx
variable {«u» D } [Q z Finite F D z] [Q z Nonempty F D z]
  {Γ : Ctx G Series.pack «u» L D} {Δ }
  {x : Q z D z → «X» z.1 z.2}

def Slices (Γ : Ctx G Series.pack «u» L D) (Δ : Q i Ctx F L i ν j D ..)  :=
  tail i «u» Q j Γ.A _ = V Δ i A j ∧ Γ.b (i,j) = V Δ i b j
section
variable (h : Γ.Slices Δ)
include h

theorem Slices.price : Γ.price = Asymptotic.pack «u» v (Δ · |>.price) := by
  simp  [Ctx.price, Asymptotic.pack_mk]
  exact Asymptotic.mk_congr <| eventually_tensor .. |>.mpr
      <| h.mono μ i hi .of_forall ν j congrArg₂ _ (hi j).2 (hi j).1

theorem Slices.charge p
    (x : Q z D z → «X» ..) :
    Γ.charge G ProbeRequest.pack «u» p x =
      Asymptotic.pack «u» v ν i Δ i |>.charge F p i ν j x _ := by
  have hs : ProbeRequest.pack «u» p |>.P.seed.Slices (p · |>.P.seed) :=
    .of_forall μ _ _ .intro rfl rfl
  simp  [ inc, Asymptotic.pack_sub]
  exact congrArg₂ _ W congrArg₂ _ (by
    filter_upwards [h]
    simp_all  : Γ.request Res ProbeRequest.pack x |>.Slices
      _).price h.price hs.price

theorem Slices.more b :
    Γ.more b |>.Slices ν i Δ i |>.more ν j b (i,j) := by
  filter_upwards [h] with i hi
  exact ν j ⟨hi j |>.1, congrArg (· + b _) (hi j).2⟩
end

/-- Assignments split after a free addition. -/
theorem Assigns.slices_exists : Γ.Assigns (ν z A ..) x → ∃ (b : Q z Body ..)
      (Δ : Q i Ctx ..),
      Γ.Free b ∧ V Γ.more b Slices Δ ∧
      tail i «u» V Δ i Assigns F A i ν j x _ := by
  intro hx
  let b z := Body.tap (Series.pack «u» L |>.lab z) 0 <| x z
  let Δ i  :=
    if hs : tail j v V Γ.b (i,j) Sep then
      ⟨ν j Γ.A _, ν j Γ.b _ + b _,
        hs.mono μ _ h h.add_right _⟩
    else base _ ν j Γ.A _
  have hs := eventually_tensor .. |>.mp Γ.sep
  use b, Δ, hx.2, hs.mono μ i hi by simp [Δ, hi]
  filter_upwards [hs, eventually_tensor .. |>.mp hx.1] with i hi hx
  simp  [Δ, dite_eq_left hi]
  use hx, at_body <| .of_forall ν j by simp [b, add_assoc]
end Ctx
/-! ### Packing reads -/
namespace Read
variable [R i j Finite G «X» i j] [R i j Nonempty G «X» i j]
  («R» «S» : Q i Read F L i F A i)

def pack  : Read G Series.pack «u» L ν z A z.1 z.2 :=
  «mk» _ <| ProbeRequest.pack «u» («R» · |>.rep)
section
variable {«u» «R» «S»}
  {p q : Q i ProbeRequest F L i F «X» i}

theorem ub_mk_pack {d }
    (h : tail i «u» X «mk» _ F p i UB G «mk» F A i F q i <| d i) :
    X «mk» (ν z A ..) G ProbeRequest.pack «u» p UB
      G «mk» _ G ProbeRequest.pack «u» q <| Asymptotic.pack «u» v d := by
  intro D _ _ Γ x hx
  obtain ⟨b, Δ, hb, hs, hΔ⟩ := hx.slices_exists
  rw [Ctx.eval_mk hx, Ctx.eval_mk hx,
    ← hb.charge _, ← hb.charge _,
    hs.charge, hs.charge, ← Asymptotic.pack_add]
  apply Asymptotic.pack_mono
  filter_upwards [h, hΔ] with i hi hΔ
  simpa  [Ctx.eval_mk hΔ] using hi hΔ

theorem mk_pack_mono (h : tail i «u» «mk» _ F p i ≤ «mk» F A i F q i) :
    «mk» (fun z : ι × κ => A ..) G ProbeRequest.pack «u» p ≤ «mk» _ G ProbeRequest.pack «u» q := by
  rw [le_iff_ub_zero, ← map_zero <| Asymptotic.pack ..]
  exact ub_mk_pack <| h.mono k le_iff_ub_zero.mp

theorem ub_pack {d } (h : tail i «u» V «R» i UB F «S» i <| d i) :
    pack «u» «R» |>.UB G pack «u» «S» <| Asymptotic.pack «u» v d := by simp_all [pack, ub_mk_pack]

theorem pack_mono : (tail i «u» «R» i ≤ «S» i) → pack «u» «R» ≤ pack «u» «S» := by
  simp_all [pack, mk_pack_mono]
end

/-- Representative rule. -/
theorem pack_eq_mk {«u» : Ultrafilter ι} «R»
    {p : Q i ProbeRequest F L i _} (h : tail i «u» «R» i = «mk» F A i F p i) :
    pack «u» «R» = «mk» _ G ProbeRequest.pack «u» p:= le_antisymm (mk_pack_mono
        <| h.mono μ i hi mk_rep _ |>.trans hi |>.le)
    <| mk_pack_mono <| h.mono μ i hi mk_rep _ |>.trans hi |>.ge

theorem cost_pack : X pack «u» «R» cost = Asymptotic.pack «u» v («R» · |>.cost) := by
  rw [cost, pack, Ctx.eval_mk <| Ctx.assigns_base ..]
  have hs : (Ctx.base G Series.pack «u» L ν z A z.1 z.2).Slices
      ν i Ctx.base .. := .of_forall μ _ _ .intro rfl rfl
  rw [hs.charge]
  rfl

theorem pack_sup : pack «u» (ν i «R» i ⊔ «S» i) = pack «u» «R» ⊔ pack «u» «S» := by
  rw [pack_eq_mk (p := ν i «R» i |>.rep.join V «S» i rep), pack, pack, ← mk_join]
  exact .of_forall ν i by rw [mk_join, mk_rep, mk_rep]

theorem pack_tap a (f : R i j «X» .. → Y i j) :
    pack «u» (ν i (tap a <| f i : Read F L i <| A i)) =
      tap a fun z : ι × κ => f z.1 z.2 :=
  pack_eq_mk (p := ν i ProbeRequest.tap G Function.const _ a _) _ <| .of_forall k rfl
variable {«u» «R» «S»}

theorem realizes_pack {b : R i j Body ..}
    (h : tail i «u» V «R» i Realizes <| b i) : pack «u» «R» |>.Realizes ν z b .. := by
  intro D _ _ Γ x hx
  obtain ⟨c, Δ, hc, hs, hΔ⟩ := hx.slices_exists
  rw [pack, Ctx.eval_mk hx, ← hc.charge, ← hc.price_add, ← hc.price, ← Ctx.more_more,
    hs.charge, hs.more _ |>.price, hs.price, ← Asymptotic.pack_sub]
  apply Asymptotic.pack_congr
  filter_upwards [h, hΔ] with i hi hΔ using hi hΔ

theorem blend_pack «u» {Rm t }
    («k» : Q i Blend t F «R» i F «S» i <| Rm i) :
    Nonempty <| Blend t G pack «u» «R» G pack «u» «S» <| pack «u» Rm := by
  have auxLemma «u» (p : Q i ProbeRequest F L i <| «X» i) :
    (ProbeRequest.pack ..).P.seed.price = Asymptotic.pack «u» v (p · |>.P.seed.price) :=
        Ctx.Slices.price <| .of_forall μ _ _ .intro rfl rfl
  let p i := «k» i |>.p
  let q i := «k» i |>.p.rebody V «k» i v₁
  let m i := «k» i |>.p.rebody V «k» i vm
  refine .intro ⟨ProbeRequest.pack .., _, _, _,
    _, pack_eq_mk _ <| .of_forall («k» · |>.e₀),
    pack_eq_mk (p := q) _ <| .of_forall («k» · |>.e₁),
    pack_eq_mk (p := m) _ <| .of_forall («k» · |>.em),
    eventually_tensor .. |>.mpr <| .of_forall («k» · |>.slide), J⟩
  rw [auxLemma «u» m, auxLemma .., auxLemma «u» q, ← map_smul, ← map_smul, ← map_add]
  exact Asymptotic.pack_congr <| .of_forall («k» · |>.«fee»)

theorem interp_pack {Rm t }
    (h: tail i «u» Interp t F «R» i F «S» i <| Rm i): Interp t G pack «u» «R» G pack «u» «S»
        <| pack «u» Rm :=
      by
  intro ε hε
  let localVal := Asymptotic.const v ε
  have pick i :
      ∃ a b c, Nonempty (Blend t a b c) ∧ (Interp t F «R» i .. →
        a.UB .. ∧ b.UB .. ∧
        V Rm i UB c localVal)
  by_cases «k» : Interp t F «R» i F «S» i <| Rm i
  obtain ⟨_,_,_,h1,h2⟩ := «k» ε hε
  exact ⟨_,_,_,h1,Function.const _ h2⟩
  exact ⟨_,_,_,blend_refl t <| «R» i,(«k» · |>.elim)⟩
  choose a b c hb hq using pick
  exact Asymptotic.pack_const_const .. ▸ ⟨_,_,_, blend_pack «u» (hb · |>.some),
    ub_pack <| h.mono μ i «k» hq i «k» |>.1,
    ub_pack <| h.mono μ i «k» (hq i «k»).2.1,
    ub_pack <| h.mono μ i «k» (hq i «k»).2.2⟩
end Read

/-! ### Packing probes -/
variable {L : ι → Series v}
  {I «J» }
namespace Probe
variable [R i j Finite G «X» i j] [R i j AddCommGroup G «X» i j]
    [R i j Finite G Y i j] [R i j AddCommGroup G Y i j]
  («P» «Q» : Q i Probe F L i I F «X» i)

def pack   :=
  «mk» I <| Raw.pack «u» («P» · |>.rep)

theorem defect_pack_raw I («P» «Q» : Q i Raw F L i <| «X» i) :
    X «mk» I G Raw.pack «u» «P» defect G «mk» I G Raw.pack «u» «Q» =
      Asymptotic.pack «u» v ν i X «mk» I F «P» i defect <| «mk» I <| «Q» i := by
  simp  [defect_eq_mk, Asymptotic.pack_mk]
  rfl

theorem mk_pack I («P» : Q i Raw F L i <| «X» i) :
    «mk» I G Raw.pack «u» «P» = pack «u» («mk» I <| «P» ·) := by
  unfold pack
  apply le_antisymm <;> rw [← defect_eq_zero, defect_pack_raw] <;>
    simp   <;> exact map_zero _

theorem defect_pack :
    X pack «u» «P» defect G pack «u» «Q» = Asymptotic.pack «u» v ν i «P» i |>.defect <| «Q» i := by
  simp  [pack, defect_pack_raw]

theorem pack_tap a : pack «u» (ν i (tap a : Probe F L i I <| «X» i)) = tap a := by
  simp  [tap, tapSeq, ← mk_pack]

theorem len_pack : X pack «u» «P» len = Asymptotic.pack «u» v («P» · |>.len) := by
  rw [pack, len_mk]
  have he i : V «P» i len = («P» i).rep.len I := len_def _
  simp [he, Raw.len, Ctx.price, Asymptotic.pack_sub, Asymptotic.pack_mk]

theorem pack_shift a : pack «u» ν i «P» i |>.shift a = X pack «u» «P» shift a := by
  show pack «u» (ν i «mk» ..) = («mk» ..).shiftSeq _
  rw [← mk_pack, ← mk_shift]

theorem pack_ask («R» : Q i Probe _ I _) (f : R i j «X» .. →+ Y i j) :
    pack «u» (ν i «P» i |>.ask F «R» i <| f i) =
      X pack «u» «P» ask G pack «u» «R» ν z f .. := by
  show pack «u» (ν i «mk» ..) = («mk» ..).ask Res «mk» _
  rw [← mk_pack, ← mk_ask _ _ _ le_rfl]

theorem pack_pull a (f : R i j Y i j →+ «X» ..) :
    pack «u» (ν i «P» i |>.pull a <| f i) = X pack «u» «P» pull a ν z f .. := by
  simp_rw [pull]
  rw [pack_ask, pack_tap]

theorem pack_res : «J» ≤ I → pack «u» ν i «P» i |>.res «J» = X pack «u» «P» res «J» := by
  intro h
  show pack «u» (ν i «mk» ..) = («mk» ..).res «J»
  rw [← mk_pack,  mk_res _ h]

theorem pack_sup : pack «u» (ν i «P» i ⊔ «Q» i) = pack «u» «P» ⊔ pack «u» «Q» :=
  pack_ask ..

theorem pack_focus a: I ≤ «J» → pack «u» ν i «P» i |>.focus «J» a
    = X pack «u» «P» focus «J» a:= by
  intro h
  apply eq_focus h
  rw [← pack_res _ _ h]
  simp  [res_focus _ _ h]
  intro K «k» ha
  rw [← pack_res _ _ «k»]
  simp  [res_focus_apart _ _ h «k» ha, pack_tap]
variable {«u» «P» «Q»}

theorem pack_mono (h : tail i «u» «P» i ≤ «Q» i) : pack «u» «P» ≤ pack «u» «Q» := by
  rw [← defect_eq_zero, defect_pack, ← map_zero <| Asymptotic.pack ..]
  exact Asymptotic.pack_congr <| h.mono k defect_eq_zero.mpr

theorem pack_congr (h : tail i «u» «P» i = «Q» i) : pack «u» «P» = pack «u» «Q» :=
  le_antisymm (pack_mono <| h.mono μ _ hi hi.le) <| pack_mono <| h.mono μ _ hi hi.ge
end Probe
end

variable {ι } {«u» : Ultrafilter ι} {L : Series «u»} {«W» : World L}
  {«X» Y «Z» : ι → Type}
  {A : Q i Env F «X» i} {«B» : Q i Env F Y i} 
  {I «J» K a b c }
section
variable [Q i Finite F «X» i] [Q i Nonempty F «X» i]
  [Q i Finite F Y i] [Q i AddCommGroup F Y i]

def Probe.read («P» : Probe L I Y) f   :=
  Read.mk A receipt _ P.rep f
namespace World
variable {x }

theorem sees_read {f } (hf : tail i «u» V A i Typed I <| f i) {«P» : Probe L I Y} :
    W.Sees (P.read f : Read L A) x ↔
      W.Assigns A x ∧ W.Has «P» μ i «w» f i <| x i «w» := by
  rw [ has_iff]
  exact and_congr_right ν hx V and_iff_right F hx.typed hf symm
end World

theorem Probe.read_mk (p : Raw L Y) {f } (hf : tail i «u» V A i Typed I <| f i) :
    X «mk» I p read f = Read.mk A receipt _ p f :=
  Read.ext names _ _ hx by
    rw [World.sees_read hf, World.has_mk, World.sees_mk, and_iff_right <| hx.typed hf]
end
namespace Probe
open World
variable [Q i Finite F Y i] [Q i AddCommGroup F Y i]

theorem cost_read_id («P» : Probe L I Y) :
    (P.read k id : Read L ν i Env.atom I _).cost =
      P.defect F tap 0 := by
  rw [Read.cost, read, Ctx.eval_mk <| Ctx.assigns_base ..]
  simpa   using! defect_mk_tap I P.rep 0 |>.symm

variable [Q i Finite F «X» i] [Q i Nonempty F «X» i]
  {f : Q i «X» i → Y i}
    (hf : tail i «u» V A i Typed I F f i)
include hf
variable («P» «Q» : Probe L I Y)

/-- Defect bound. -/
theorem read_ub : (P.read f : Read L A).UB F Q.read f <| P.defect «Q» := by
  intro D _ _ Γ x hx
  rw [read, read, Ctx.eval_mk hx, Ctx.eval_mk hx]
  apply Ctx.charge_le_add hx
  intro D' _ _ Δ y hy hq
  simpa   using Ctx.inc_le_defect («P» := P.rep)  F hy.typed hf hq

theorem read_mono {«P» «Q» : Probe L I Y} : «P» ≤ «Q» → (P.read f : Read L A) ≤ Q.read f := by
  intro h
  rw [Read.le_iff_ub_zero, ← defect_eq_zero.mpr h]
  exact read_ub hf ..

theorem read_sup : («P» ⊔ «Q» |>.read f : Read L A) = P.read f ⊔ Q.read f :=
  Read.ext names _ _ hx by simp [sees_read hf, hx]

theorem read_tap a : ((tap a : Probe L I Y).read f : Read L A) = Read.tap a f :=
  Read.ext names _ _ hx by simp [sees_read hf, sees_tap, has_tap, hx.typed hf]

theorem read_congr {g } (h : tail i «u» f i = g i) («P» : Probe L I Y) :
    (P.read f : Read L A) = P.read g := by
  apply Read.ext
  intro _ _ hx
  simp  [sees_read hf, sees_read <| by filter_upwards [hf,h] with i hi ki using ki ▸ hi, hx]
  constructor <;> exact ν «k» k.congr <| h.mono μ _ hi by rw [hi]

theorem read_ub_bot  : (P.read f : Read L A).UB ⊥ <| P.defect <| tap 0 := by
  simpa [read_tap hf] using read_ub hf «P» <| tap 0
end Probe
namespace Read
variable [Q i Finite F «X» i] [Q i Nonempty F «X» i] {t : ℝ}

theorem interp_read_shift [Q i Finite <| Y i] [Q i AddCommGroup <| Y i]
    {f } (hf : tail i «u» V A i Typed I <| f i)
    («P» : Probe L I Y) (h : c = C 1 t • a + t • b) :
    Interp t (P.shift a |>.read f : Read L A)
      (P.shift b |>.read f) <| P.shift c |>.read f := by
  simpa [Probe.shift, Probe.shiftSeq, Probe.read_mk _ hf] using (by
    refine Blend.interp ⟨_, _, _, _,
      _, rfl, rfl, rfl, J, J⟩
    subst c
    exact .of_forall ν i Body.Slide.refl _ |>.shift ..
    simpa  [Raw.seed_shift] using Ctx.price_shift_mix _ h)

variable [Q i Finite F Y i] [Q i Nonempty F Y i]
  {f : Q i Y i → «X» i}
    (hf : tail i «u» V «B» i «Local» F A i F f i)
include hf

theorem comap_read [Q i Finite <| «Z» i] [Q i AddCommGroup <| «Z» i]
    {g } (hg : tail i «u» V A i Typed I <| g i) («P» : Probe L I «Z») :
    ((P.read g : Read L A).comap f : Read L «B») =
      P.read μ i y g i <| f i y := by
  apply ext
  intro _ _ hx
  simp [World.sees_comap hf, World.sees_read hg, World.sees_read (by
  filter_upwards [hg,hf] with i hi ki using hi.comp ki : tail i «u» V «B» i Typed I ν y g ..),
     hx.map hf]
end Read
namespace Probe
variable [Q i Finite F «X» i] [Q i AddCommGroup F «X» i]
    {b : Q i Body F L.lab i F «X» i}

theorem realizes_read_ofBody [Q i Finite <| Y i] [Q i Nonempty <| Y i] (h : Valid L b)
    {f } (hf : tail i «u» V «B» i Typed I <| f i) :
    (ofBody L I b |>.read f : Read L «B»).Realizes ν i b i |>.comap <| f i := by
  rw [← mk_ofBody h, read_mk _ hf]
  exact Read.realizes_mk_ofBody ..
end Probe
namespace Read
variable {κ v }
  {L : ι → Series v} {«X» Y : ι → κ → Type} {A : R i j Env G «X» i j}
  [R i j Finite G «X» i j] [R i j Nonempty G «X» i j]

theorem pack_read [R i j Finite <| Y i j] [R i j AddCommGroup <| Y i j]
    («P» : Q i Probe _ I _) {f : R i j «X» .. → Y i j}
    (hf : tail i «u» tail j v (A ..).Typed I <| f i j) :
    pack «u» (ν i T w V «P» i read f i G Read F L i F A i) =
      X Probe.pack «u» «P» read ν z f z.1 z.2 := by
  rw [Probe.pack, Probe.read_mk _ <| eventually_tensor .. |>.mpr hf]
  exact pack_eq_mk (p := ν i .«mk» ..) _ <| .of_forall k rfl
