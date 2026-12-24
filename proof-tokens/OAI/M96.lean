import OAI.M93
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

open Classical
section

variable {ι «u»} {L : Ultrafilter.Series «u»} {«W» : L.World}
  {«X» Y : ι → Type}
  {I «J» a b s}
  {x x' : W.Val «X»} {y : W.Val Y} [Finite.Each «X»] [AddCommGroup.Each «X»]
  [Finite.Each Y] [AddCommGroup.Each Y]

structure _root_.Cone.Sector.Probe (L : «u».Series) I («X» : ι → Type)
    [Finite.Each «X»] [AddCommGroup.Each «X»] where
  Cone.Sector.Probe.ofPred ::
  pred : ∀ «W» : L.World, W.Val «X» → Prop
  repr : E «p» pred = μ «W» x W.Typed I x ∧ W.Supplies «p» x
def _root_.Ultrafilter.Series.World.Has «W»  («P» : Cone.Sector.Probe L I «X») x   := P.pred «W» x
variable {«P» «Q» : Cone.Sector.Probe L I «X»}
section
/-- Project raw probe to probe on sector I. -/
def _root_.Cone.Sector.probeMk I («P» : L.Raw «X») : Cone.Sector.Probe L I «X» := receipt _ «P» rfl

theorem _root_.Cone.Sector.Probe.ext (h : ∀ («W» : L.World) x, W.Has «P» x ↔ W.Has «Q» x) : «P» =
    «Q» := by
  have : P.pred = Q.pred
  funext
  exact propext Res h
  cases «Q»
  cases this
  rfl

instance : PartialOrder G I.Probe L «X» where
  le «P» «Q» := ∀ («W» : L.World) x, W.Has «Q» x → W.Has «P» x
  le_refl _ _ _ h := h
  le_trans _ _ _ h «k» «W» x := by tauto
  le_antisymm _ _ h «k» := Cone.Sector.Probe.ext <| by tauto
variable («P» )
def _root_.Cone.Sector.Probe.rep := P.repr.choose

@[simp] theorem _root_.Cone.Sector.Probe.mk_rep: I.probeMk P.rep
    = «P»:= Cone.Sector.Probe.ext μ «W» x iff_of_eq X P.repr.choose_spec.congrFun «W» x symm
theorem _root_.Cone.Sector.Probe.mk_surjective : Function.Surjective (I.probeMk : L.Raw «X» → _) :=
    (⟨_, Cone.Sector.Probe.mk_rep ·⟩)
end
theorem _root_.Cone.Sector.Probe.le_iff : «P» ≤ «Q» ↔ ∀ («W» : L.World) x, W.Has «Q» x → W.Has «P»
    x := Iff.rfl

theorem _root_.Ultrafilter.Series.World.Has.mono : W.Has «Q» x → «P» ≤ «Q» → W.Has «P» x := by tauto
theorem _root_.Ultrafilter.Series.World.has_mk {«P» } : W.Has F I.probeMk «P» x ↔ W.Typed I x ∧
    W.Supplies «P» x := Iff.rfl
theorem _root_.Ultrafilter.Series.World.has_iff : W.Has «P» x ↔ W.Typed I x ∧ W.Supplies P.rep x :=
    by rw [← Ultrafilter.Series.World.has_mk, Cone.Sector.Probe.mk_rep]
section
variable (hx : W.Has «P» x)
include hx
theorem _root_.Ultrafilter.Series.World.Has.typed : W.Typed I x :=
    Ultrafilter.Series.World.has_iff.mp hx

theorem _root_.Ultrafilter.Series.World.Has.congr (h : tail i «u» x i = x' i) : W.Has «P» x' := by
  rw [Ultrafilter.Series.World.has_iff] at hx ⊢
  use hx.1.congr h
  exact hx.2.congr h
end

theorem _root_.Ultrafilter.Series.World.has_const («W» : L.World) («P» : I.Probe L «X») (f : Q i
    «X» i) : W.Has «P» μ i _ f i :=
  Ultrafilter.Series.World.has_iff.mpr mk Res Ultrafilter.Series.World.typed_const mk (.of_forall k
      .of_forall k k rfl) .of_forall k
      Ultrafilter.Series.Ctx.supplies_const ..
@[simp] theorem _root_.Ultrafilter.Series.World.has_zero : W.Has «P» 0 := W.has_const ..
section
variable (hx : W.Has «P» x)
include hx

theorem _root_.Ultrafilter.Series.World.Has.add (hx' : W.Has «P» x') : W.Has «P» <| x + x' := by
  rw [Ultrafilter.Series.World.has_iff] at hx hx' ⊢
  use hx.1.add hx'.1
  exact hx.2.add hx'.2

theorem _root_.Ultrafilter.Series.World.Has.neg : W.Has «P» <| -x := by
  rw [Ultrafilter.Series.World.has_iff] at hx ⊢
  use hx.1.map _
  exact hx.2.neg

theorem _root_.Ultrafilter.Series.World.Has.sub (hx' : W.Has «P» x') :
    W.Has «P» <| x - x' := by rw [sub_eq_add_neg]; exact hx.add hx'.neg
end

theorem _root_.Ultrafilter.Series.World.has_sum {κ} {x: κ → W.Val «X»} {d}:
    (J Local j d W.Has «P» <|
    x j) → W.Has «P»
    (∑ j ∈ d, x j) :=
  Finset.sum_induction x _ (k k Ultrafilter.Series.World.Has.add) Ultrafilter.Series.World.has_zero

theorem _root_.Cone.Sector.Probe.mk_le_mk {«P» «Q» } :
    I.probeMk «P» ≤ I.probeMk «Q» ↔
      ∀ «C» [Finite.Each «C»] [Nonempty.Each «C»]
        (Γ : L.Ctx «C») (x : Q i «C» i → «X» i),
        Γ.Typed I x → Γ.Supplies «Q» x → Γ.Supplies «P» x := by
  constructor
  intro h «C» _ _ Γ x hx hq
  exact Ultrafilter.Series.World.generic_supplies.mp (P h mk F (ν h
      Ultrafilter.Series.World.local_atom.mp w le_rfl.lift_local h.mono k
        Cone.Env.local_atom.mpr) hx Ultrafilter.Series.World.generic_supplies.mpr hq).2
  exact fun h «W» x mk hx hq => receipt hx hx.1 V hx.2.and hq.2 mono μ _ hc P h _ hc.1 hc.2
/-! ### Taps, restrictions, products and shifts -/
section
def _root_.Cone.Sector.Probe.tapSeq (s : ι → Plane) : I.Probe L «X» := I.probeMk F
    Ultrafilter.Series.Raw.tap s
def _root_.Plane.probeTap (a : Plane) : I.Probe L «X» :=
    Cone.Sector.Probe.tapSeq a
variable («P» )
def _root_.Cone.Sector.Probe.res «J»  := Cone.Sector.probeMk «J» P.rep

def _root_.Cone.Sector.Probe.pi {κ } [Finite κ] {Y : κ → ι → Type}
    [Q j Q i Finite <| Y j i] [Q j Q i AddCommGroup <| Y j i]
    («Q» : Q j I.Probe L F Y j) : I.Probe L ν i Q j Y j i :=
  letI := Fintype.ofFinite κ
  I.probeMk F Ultrafilter.Series.Raw.pi («Q» · |>.rep)

def _root_.Ultrafilter.Series.probeOfBody (L : «u».Series) I {«X» }
    [Finite.Each «X»] [AddCommGroup.Each «X»]
    (b : Q i Cone.PriceModel.Body F L.lab i <| «X» i) : Cone.Sector.Probe L I «X» :=
  if h : L.probeCalculusValid b then I.probeMk h.rawOfBody else Plane.probeTap
      0
def _root_.Cone.Sector.Probe.shiftSeq s   := I.probeMk F P.rep.shift s
def _root_.Cone.Sector.Probe.shift a   := P.shiftSeq k a

theorem _root_.Ultrafilter.Series.probeCalculusValid.mk_ofBody {b : Q i
    Cone.PriceModel.Body _ <| «X» i} (h : L.probeCalculusValid b) :
    I.probeMk h.rawOfBody = L.probeOfBody I b := by
        rw [Ultrafilter.Series.probeOfBody, dite_eq_left h]
end

theorem _root_.LE.le.has_res (h : «J» ≤ I) : W.Has F P.res «J» x ↔ W.Typed «J» x ∧ W.Has «P» x := by
  rw [ Ultrafilter.Series.World.has_iff («P» := «P»)]
  use ν hx receipt hx.1 F hx.1.mono h hx.2, by tauto

theorem _root_.LE.le.mk_res («P» : L.Raw «X») : «J» ≤ I → «J».probeMk «P» = V I.probeMk «P» res «J»
    := by
  intro h
  apply Cone.Sector.Probe.ext
  intro «W» x
  rw [h.has_res]
  use ν hx receipt hx.1 F hx.1.mono h hx.2, ν hx mk hx.1 hx.2.2

theorem _root_.Function.shiftSeq_surjective s :
    Function.Surjective fun «W» : Ultrafilter.Series.World L => W.shiftSeq s :=
  by
  intro «W»
  use W.shiftSeq <| -s
  simp [Ultrafilter.Series.World.shiftSeq_shiftSeq]
section
theorem _root_.Ultrafilter.Series.World.has_tapSeq : W.Has (Cone.Sector.Probe.tapSeq s : I.Probe L
    «X») x ↔ W.Typed I x ∧ W.AtSeq s x := by
  rw [Cone.Sector.Probe.tapSeq, Ultrafilter.Series.World.has_mk,
      Ultrafilter.Series.World.supplies_tap]
theorem _root_.Ultrafilter.Series.World.has_tap : W.Has (a.probeTap : Cone.Sector.Probe L I «X») x
    ↔ W.Typed I x ∧ W.At a x := Ultrafilter.Series.World.has_tapSeq

theorem _root_.Ultrafilter.Series.World.has_shiftSeq : V W.shiftSeq s Has F P.shiftSeq s x ↔ W.Has
    «P» x := by
  rw [Cone.Sector.Probe.shiftSeq, Ultrafilter.Series.World.has_mk,
      Ultrafilter.Series.World.shiftSeq_typed, Ultrafilter.Series.World.supplies_shift]
  exact Ultrafilter.Series.World.has_iff.symm
theorem _root_.Ultrafilter.Series.World.has_shift : V W.shift a Has F P.shift a x ↔ W.Has «P» x :=
    Ultrafilter.Series.World.has_shiftSeq
variable {κ }

end
section

theorem _root_.Cone.Sector.Probe.mk_shift («P» : L.Raw «X») s : I.probeMk F P.shift s = V I.probeMk
    «P» shiftSeq s := by
  apply Cone.Sector.Probe.ext
  intro «W» x
  obtain ⟨«W»,rfl⟩ := s.shiftSeq_surjective «W»
  simp only [Ultrafilter.Series.World.has_shiftSeq, Ultrafilter.Series.World.has_mk,
      Ultrafilter.Series.World.shiftSeq_typed, Ultrafilter.Series.World.supplies_shift]

end

/-! ### Linear maps -/

/-- Ask for P on x and Q on fx. -/
abbrev _root_.Ultrafilter.Series.Raw.ask: L.Raw «X» → L.Raw Y → (Q i «X» i →+ Y i) → L.Raw «X»:=
    names «P» «Q» f
    { P.prod «Q» with
    b := ν i V V P.prod «Q» b i comap ν a fee fee a.1 G f i a.1 a.2
    valid := Ultrafilter.Series.probeCalculusValid.valid_comap V P.prod «Q» valid (by simp) k k by
        simp }

/-- On y, ask that for some I-typed x, there is supply of P on x and Q on y+fx.
After negating the witness, the last test becomes y-fx instead. -/
abbrev _root_.Ultrafilter.Series.Raw.tr («P» : L.Raw «X») (I : Cone.Sector) («Q» : L.Raw Y) (f : Q
    i «X» i →+ Y i) : L.Raw Y where
  Y i := «X» i × V P.prod «Q» Y i
  «B» i := Cone.Sector.atom .. |>.prod _
  addB i := I.additiveEnv_atom.prod F V P.prod «Q» addB i
  b i := V V P.prod «Q» b i comap ν a fee (a.2.1, a.1 + f i a.2.1) a.2.2
  valid := by
    apply Ultrafilter.Series.probeCalculusValid.valid_comap V P.prod «Q» valid
    simp_all [add_add_add_comm]
    rintro i   e
    grind
section
variable («P» ) («Q» : Cone.Sector.Probe L «J» Y) (f )

def _root_.Cone.Sector.Probe.ask :=
  I.probeMk G P.rep.ask Q.rep f

def _root_.Cone.Sector.Probe.tr :=
  «J».probeMk W P.rep.tr I Q.rep f
def _root_.Cone.Sector.Probe.pull : I.Probe L Y → Plane → (Q i «X» i →+ Y i) → I.Probe L «X» := μ
    «P» a a.probeTap.ask «P»
def _root_.Cone.Sector.Probe.transfer («Q» : I.Probe L Y) f  («P» : I.Probe L «X»)  := P.tr «Q» f
end

def _root_.Ultrafilter.Series.World.send («W» : L.World) (f : Q i «X» i →+ Y i) : W.Val «X» →+
    W.Val Y where
  toFun x i «w» := f i <| x i «w»
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

section
section
variable {«P» : L.Raw «X»} {«Q» : L.Raw Y} {f}
  (h : I ≤ «J»)
include h

-- 86
theorem _root_.LE.le.has_mk_ask :
    W.Has F I.probeMk G P.ask «Q» f x ↔
      W.Has F I.probeMk «P» x ∧ W.Has F «J».probeMk «Q» G W.send f x := by
  constructor
  intro mk hx hs
  let receipt z hz hf := Ultrafilter.Series.World.supplies_iff.mp hs
  let mk hp hq := Ultrafilter.Series.World.supplies_prod.mp <|
      Ultrafilter.Series.World.supplies_iff.mpr receipt z hz Ultrafilter.Series.World.free_comap.mp
      hf |>.2
  use .intro hx hp
  constructor
  exact V hx.mono h map ν i f i
  assumption
  intro receipt ⟨hx, hp⟩ _ hq
  let receipt z hz hf := Ultrafilter.Series.World.supplies_iff.mp <|
      Ultrafilter.Series.World.supplies_prod.mpr mk hp hq
  use hx
  exact Ultrafilter.Series.World.supplies_iff.mpr receipt z hz
      Ultrafilter.Series.World.free_comap.mpr mk F hx.1.pair hz.1 hf

end
variable  {«Q» : Cone.Sector.Probe L «J» Y}
section
variable {f } (h : I ≤ «J»)
include h

theorem _root_.LE.le.has_ask :
    W.Has G P.ask «Q» f x ↔ W.Has «P» x ∧ W.Has «Q» G W.send f x := by
  rw [Cone.Sector.Probe.ask, h.has_mk_ask, Cone.Sector.Probe.mk_rep, Cone.Sector.Probe.mk_rep]

-- 94
theorem _root_.LE.le.has_tr :
    W.Has G P.tr «Q» f y ↔ E x W.Has «P» x ∧ W.Has «Q» C y G W.send f x := by
  rw [Cone.Sector.Probe.tr]
  conv_rhs => rw [← «P».mk_rep, ← «Q».mk_rep]
  constructor
  intro mk hy hs
  let receipt xz hxz hf := Ultrafilter.Series.World.supplies_iff.mp hs
  let mk hx hz := Ultrafilter.Series.World.local_prod.mp hxz
  have := Ultrafilter.Series.World.local_atom.mp hx
  let mk hp hq := Ultrafilter.Series.World.supplies_prod.mp <|
      Ultrafilter.Series.World.supplies_iff.mpr receipt _ hz Ultrafilter.Series.World.free_comap.mp
      hf |>.2
  refine receipt _ F Ultrafilter.Series.World.Has.neg G .intro this hp J
  rw [map_neg, sub_neg_eq_add]
  exact ⟨hy.add <| this.mono h |>.map _, hq⟩
  intro mk x mk hx hq
  have mk hx hp := hx.neg
  have mk hy hq := hq
  have := hy.sub F V hx.mono h map ν i f i
  simp [Ultrafilter.Series.World.send, Pi.sub_def] at this
  rw [sub_eq_add_neg, ← map_neg] at hq
  let receipt z hz hf := Ultrafilter.Series.World.supplies_iff.mp <|
      Ultrafilter.Series.World.supplies_prod.mpr mk hp hq
  use this
  exact Ultrafilter.Series.World.supplies_iff.mpr receipt _
      (Ultrafilter.Series.World.local_prod.mpr mk F Ultrafilter.Series.World.local_atom.mpr hx hz)
      Ultrafilter.Series.World.free_comap.mpr mk w
      this.1.pair hx.1.pair hz.1 hf
end

theorem _root_.Ultrafilter.Series.World.has_pull {«P» : I.Probe L Y} {f } :
    W.Has G P.pull a f x ↔ W.Has (a.probeTap : I.Probe L «X») x ∧
      W.Has «P» μ i «w» f i <| x i «w» := le_rfl.has_ask

theorem _root_.Ultrafilter.Series.World.has_transfer {«Q» f } :
    W.Has G Q.transfer f «P» y ↔
      E x W.Has «P» x ∧ W.Has «Q» μ i «w» y i «w» - f i G x i «w» := le_rfl.has_tr
end
section

end

/-! ### Lattice operations -/

def _root_.Cone.Sector.Probe.patch («P» : I.Probe L «X») («Q» : Cone.Sector.Probe L «J» «X»)  :=
    P.tr «Q» k .id _
section
variable {«Q» : «J».Probe L «X»} (h : I ≤ «J»)
include h

theorem _root_.LE.le.has_ask_id :
    W.Has (P.ask «Q» k .id _) x ↔ W.Has «P» x ∧ W.Has «Q» x := h.has_ask

theorem _root_.LE.le.has_patch :
    W.Has F P.patch «Q» x ↔ E y W.Has «P» y ∧ W.Has «Q» C x y := h.has_tr
end
section

instance : Lattice G I.Probe L «X» where
  sup «P» «Q» := P.ask ..
  inf «P» «Q» := P.patch «Q»
  le_sup_left _ _ _ _ h := le_rfl.has_ask_id.mp h
  le_sup_right _ _ _ _ h := le_rfl.has_ask_id.mp h
  sup_le _ _ _ h «k» _ _ hx := le_rfl.has_ask_id.mpr mk F hx.mono h hx.mono «k»
  inf_le_left _ _ _ x h := le_rfl.has_patch.mpr receipt x h by simp
  inf_le_right _ _ _ _ h := le_rfl.has_patch.mpr receipt 0 Ultrafilter.Series.World.has_zero by
      simpa
  le_inf _ _ _ h «k» _ _ hx := by
    let receipt y hy hz := le_rfl.has_patch.mp hx
    simpa using hz.mono «k» |>.add <| hy.mono h
end
@[simp] theorem _root_.Ultrafilter.Series.World.has_sup : W.Has («P» ⊔ «Q») x ↔ W.Has «P» x ∧ W.Has
    «Q» x := le_rfl.has_ask_id
theorem _root_.Ultrafilter.Series.World.has_inf : W.Has («P» ⊓ «Q») x ↔ E y W.Has «P» y ∧ W.Has «Q»
    C x y := le_rfl.has_patch

theorem _root_.Ultrafilter.Series.World.has_sup' {κ } {d : Finset κ} {hd } {«P» : κ → I.Probe L
    «X»} :
    W.Has G d.sup' hd «P» x ↔ J Local j d W.Has F «P» j x := by
  induction hd using Finset.Nonempty.cons_induction
  simp
  simp_all
section

variable {«R»}

end
end
section

variable {ι «u»} {L : Ultrafilter.Series «u»} {«W» : L.World}
  {«X» Y «C» : ι → Type} [Finite.Each «C»] [Nonempty.Each «C»]
  {I «J» a b c x} [Finite.Each «X»] [AddCommGroup.Each «X»]
  [Finite.Each Y] [AddCommGroup.Each Y]
section
/-- The context on a free sector-I port and seed, carrying the probe itself. -/
@[simps]

def _root_.Ultrafilter.Series.Raw.port («P» : L.Raw «X») (I : Cone.Sector) : L.Ctx ν i «X» i × P.Y
    i := receipt (ν i V I.atom _ prod F P.B i) P.b P.sep
variable («P» : L.Raw «X»)
def _root_.Ultrafilter.Series.Raw.len (I : Cone.Sector)  := V P.port I price - P.seed.price

theorem _root_.Ultrafilter.Series.Raw.typed_port I : P.port I |>.Typed I k Prod.fst :=
  .of_forall k Cone.Env.local_atom.mp Cone.Env.local_fst

theorem _root_.Ultrafilter.Series.Raw.supplies_port I : P.port I |>.Supplies «P» k Prod.fst :=
  Ultrafilter.Series.Ctx.Occurs.supplies receipt _ (.of_forall k Cone.Env.local_snd)
      P.valid.free_valid F .of_forall k by
  use 0
  simp; exact Cone.PriceModel.Body.comap_id _ |>.symm
end
section
/-- Exchange seeds and change variable in the port. -/
def _root_.Ultrafilter.Series.Ctx.portSwap {A «G» U «V» : Type} [AddCommGroup «G»] (x : A → «G») :
    (A × «G» × «V») × U ≃ (A × «G» × U) × «V» where
  toFun z := fee (z.1.1, x z.1.1 + z.1.2.1, z.2) z.1.2.2
  invFun z := fee (z.1.1, -x z.1.1 + z.1.2.1, z.2) z.1.2.2
  left_inv _ := by simp
  right_inv _ := by simp

variable {Γ : L.Ctx «C»} {x : Q i «C» i → «X» i}
  («P») {«Q» }

theorem _root_.Ultrafilter.Series.Raw.port_mixed : Γ.Typed I x → Γ.Supplies «Q» x
    → V Γ.prod F Q.port I inc «P»
    (μ i z x i z.1 + z.2.1) + Q.len I =
      V P.port I inc «Q» (k Prod.fst) + P.len I := by
  intro hx hq
  have : V Γ.prod F P.port I inc «Q» (μ i z -x .. + z.2.1) =
      (P.port I).inc .. :=
    V hq.neg.ext w Γ.prod_ext_left P.port I inc_add _ |>.trans
      <| Ultrafilter.Series.Ctx.inc_prod_right ..
  have aux :
  (V Γ.prod F P.port I att «Q» μ i z -x i z.1 + z.2.1).Iso
    (V Γ.prod F Q.port I att «P» μ i z x i z.1 + z.2.1)
    (Ultrafilter.Series.Ctx.portSwap <| x ·)
  constructor
  refine hx.mono μ i hi Cone.Env.isIso_iff.mpr mk J J
  intro «J» _ _ mk ⟨hc, hy, hv⟩ hu
  use receipt hc G I.additiveEnv_atom.add G Cone.Env.local_atom.mpr hi hc hy hu, hv
  intro «J» _ _ mk ⟨hc, hy, hu⟩ hv

  use receipt hc G I.additiveEnv_atom.add F I.additiveEnv_atom.neg G Cone.Env.local_atom.mpr hi hc
      hy
      hv, hu
  apply Filter.Eventually.of_forall
  intro i
  simp  [
    Function.comp_def, Ultrafilter.Series.Ctx.portSwap]
  grind
  rw [← this, Ultrafilter.Series.Ctx.inc, Ultrafilter.Series.Ctx.inc, aux.price,
      Ultrafilter.Series.Ctx.price_prod, Ultrafilter.Series.Ctx.price_prod]
  unfold Ultrafilter.Series.Raw.len
  abel

theorem _root_.Ultrafilter.Series.Raw.port_reciprocity («P» «Q» : L.Raw «X») I :
    V Q.port I inc «P» (k Prod.fst) + Q.len I =
      V P.port I inc «Q» (k Prod.fst) + P.len I := by
  rw [← «P».port_mixed (.of_forall <| by tauto : P.seed.Typed I μ i _ T 0 F «X» i) Res
      Ultrafilter.Series.Ctx.supplies_const]
  simp
  rw [ Ultrafilter.Series.Ctx.inc_prod_right ..]

def _root_.Ultrafilter.Series.Raw.inc_le_port (hx : Γ.Typed I x) (hq : Γ.Supplies
    «Q» x) : Γ.inc «P» x ≤ V Q.port I inc «P» (k Prod.fst) := by
  apply le_trans _ F le_of_eq w add_right_cancel X «P».port_mixed hx hq trans
      (Ultrafilter.Series.Raw.port_reciprocity
      ..).symm
  let Δ := Q.port I
  let receipt t ht «k» := (V Filter.eventually_ge_atTop 0 and G Δ.supplies_shift_up «P» k
      Prod.fst).exists
  apply le_trans _ <| Γ.inc_prod_shift_le Δ «P» _ ht
  rw [← Γ.inc_prod_left F Δ.shift _ ..]
  have := V k.ext F Γ.prod_ext_right _ inc_add μ i «p» x i «p».1
  rw [add_comm] at this
  exact le_of_eq this.symm
end
section
variable («P» : Cone.Sector.Probe L I «X»)

/-- Length, the port cost above seed cost. -/
def _root_.Cone.Sector.Probe.len := P.rep.len I
theorem _root_.Cone.Sector.Probe.len_def : P.len = P.rep.len I := rfl

theorem _root_.Cone.Sector.Probe.port_inc_eq_zero {«P» «Q» : L.Raw «X»} :
    V Q.port I inc «P» (k Prod.fst) = 0 ↔ I.probeMk «P» ≤ I.probeMk «Q» := by
  rw [Cone.Sector.Probe.mk_le_mk]
  constructor
  intro h _ _ _ Γ x hx hq _ _ _ Δ f he
  exact le_antisymm F X «P».inc_le_port F hx.ext he F hq.ext he trans h.le P Δ.inc_nonneg
  exact ν h P h _ F Q.typed_port I F Q.supplies_port I |>.inc

theorem _root_.Cone.Sector.Probe.len_mk I («P» : L.Raw «X») : V I.probeMk «P» len = P.len I := by
  have := «P».port_reciprocity V I.probeMk «P» rep I
  rwa [Cone.Sector.Probe.port_inc_eq_zero.mpr <| by
      simp, Cone.Sector.Probe.port_inc_eq_zero.mpr <| by simp,
    zero_add, zero_add] at this
variable {«P» «Q» : I.Probe L «X»}

theorem _root_.LT.lt.len_strictMono : StrictMono (Cone.Sector.Probe.len : I.Probe L «X» →
    «u».Asymptotic) := by
  intro «P» «Q» h
  obtain ⟨«P»,rfl⟩ := «P».mk_surjective
  obtain ⟨«Q»,rfl⟩ := «Q».mk_surjective
  have := «Q».port_reciprocity «P» I
  rw [Cone.Sector.Probe.port_inc_eq_zero.mpr h.le] at this
  have  :=
    lt_of_le_of_ne P V P.port I inc_nonneg w Ne.symm h.not_ge.mt
        Cone.Sector.Probe.port_inc_eq_zero.mp
  grind [Cone.Sector.Probe.len_mk]
theorem _root_.LE.le.len_mono : Monotone (Cone.Sector.Probe.len : I.Probe L «X» → «u».Asymptotic)
    := LT.lt.len_strictMono.monotone
variable (h : «P» ≤ «Q»)
include h

def _root_.LE.le.eq_of_len (hl : P.len = Q.len) :=
  h.eq_or_lt.resolve_right ν «k» «k».len_strictMono.ne hl

def _root_.LE.le.eq_of_len_le (hl : Q.len ≤ P.len) :=
  h.eq_of_len F h.len_mono.le_antisymm hl
end
/-! ### The modular valuation -/
section
variable («P» : L.Raw «X») («Q» : L.Raw Y) (f : Q i «X» i →+ Y i)

theorem _root_.Ultrafilter.Series.Raw.seed_ask : X P.ask «Q» f seed = V P.prod «Q» seed := by
  refine Ultrafilter.Series.Ctx.ext rfl <| funext ν i J
  simp [ Function.comp_def]

def _root_.Ultrafilter.Series.Raw.trEquiv i : Y i × «X» i × P.Y i × Q.Y i ≃ («X» i × P.Y i) × Y i ×
    Q.Y i where
  toFun z := fee fee z.2.1 z.2.2.1 (z.1 + f i z.2.1, z.2.2.2)
  invFun z := (z.2.1 - f i z.1.1,z.1.1,z.1.2,z.2.2)
  left_inv _ := by simp
  right_inv _ := by simp

end

def _root_.Cone.Sector.Probe.cap («P» : Cone.Sector.Probe L I «X») a   :=
  P.len - (Plane.probeTap a : Cone.Sector.Probe L I «X»).len
section
variable («P» «Q» : Cone.Sector.Probe L I «X»)
def _root_.Cone.Sector.Probe.defect := («P» ⊔ «Q»).len - Q.len
def _root_.Cone.Sector.Probe.Close d   := P.defect «Q» ≤ d ∧ Q.defect «P» ≤ d

theorem _root_.Cone.Sector.Probe.len_ask_add_tr  («Q» : «J».Probe L Y) f : I ≤ «J» → X P.ask «Q» f
    len +
    X P.tr «Q» f len = P.len + Q.len :=
  by
  intro h
  simp only [Cone.Sector.Probe.ask, Cone.Sector.Probe.tr, Cone.Sector.Probe.len_mk, «P».len_def,
      «Q».len_def]
  let «P» := P.rep
  let «Q» := Q.rep
  unfold Ultrafilter.Series.Raw.len
  rw [show (P.tr I «Q» f).seed = X P.ask «Q» f port I by
        refine Ultrafilter.Series.Ctx.ext rfl <| funext ν i J
        simp [Function.comp_def], (⟨.of_forall ν i Cone.Env.isIso_iff.mpr ⟨by
        intro _ _ _ mk hy receipt hx hp hq
        use .intro hx hp
        constructor
        exact ν «k» congrArg₂ _ F hy «k» G congrArg _ w hx h.trans «k»
        assumption, by
        intro _ _ _ receipt ⟨hx, hp⟩ hy hq
        use ν «k» congrArg₂ _ F hy «k» G congrArg _ w hx h.trans «k», hx, hp, hq⟩,
    .of_forall ν i by
        simp
        rfl⟩ : V V P.port I prod F Q.port «J» Iso F (P.tr ..).port «J» G «P».trEquiv «Q» f)
            |>.price, Ultrafilter.Series.Ctx.price_prod, Ultrafilter.Series.Raw.seed_ask,
                Ultrafilter.Series.Raw.seed_price_prod]
  abel

theorem _root_.Cone.Sector.Probe.len_sup_add_len_inf : («P» ⊔ «Q»).len + («P» ⊓ «Q»).len = P.len +
    Q.len :=
  «P».len_ask_add_tr «Q» _ le_rfl

-- 172
theorem _root_.Cone.Sector.Probe.defect_mk I («P» «Q» : L.Raw «X») :
    V I.probeMk «P» defect F I.probeMk «Q» = V Q.port I inc «P» k Prod.fst := by
  rw [Cone.Sector.Probe.defect, sup_comm]
  change (P Cone.Sector.Probe.ask k .id _).len - _ = _
  rw [← Cone.Sector.Probe.ext k k le_rfl.has_mk_ask.trans le_rfl.has_ask.symm,
      Cone.Sector.Probe.len_mk, Cone.Sector.Probe.len_mk]
  rw [Ultrafilter.Series.Raw.len, Ultrafilter.Series.Raw.len, Ultrafilter.Series.Ctx.inc,
      (⟨.of_forall k k k k and_assoc,
    .of_forall ν i by
        simp
        rfl⟩ : Q.ask «P» (k .id _) |>.port I |>.Iso _
      k Equiv.prodAssoc ..).price, Ultrafilter.Series.Raw.seed_ask,
          Ultrafilter.Series.Raw.seed_price_prod]
  abel
end

/-! ### Defect and approximation -/

variable {«P» «Q»  : Cone.Sector.Probe L I «X»}

theorem _root_.Cone.Sector.Probe.defect_nonneg («P» «Q» : I.Probe L «X») : Z P.defect «Q» :=
    sub_nonneg.mpr
    le_sup_right.len_mono

@[simp] theorem _root_.Cone.Sector.Probe.defect_eq_zero : P.defect «Q» = 0 ↔ «P» ≤ «Q» := by
  rw [Cone.Sector.Probe.defect, sub_eq_zero, ← sup_eq_right]
  use ν h le_sup_right.eq_of_len h.symm, congrArg Cone.Sector.Probe.len

@[simp] theorem _root_.Cone.Sector.Probe.defect_le_zero : P.defect «Q» ≤ 0 ↔ «P» ≤ «Q» := by
  rw [← Cone.Sector.Probe.defect_eq_zero]
  use (le_antisymm · <| P Cone.Sector.Probe.defect_nonneg), Eq.le
@[simp] theorem _root_.Cone.Sector.Probe.defect_self («P» : I.Probe L «X») : P.defect «P» = 0 := by
    simp

theorem _root_.LE.le.probeDefect_of_ge : «Q» ≤ «P» → P.defect «Q» = P.len - Q.len := by
  intro h
  rw [Cone.Sector.Probe.defect, sup_eq_left.mpr h]

theorem _root_.Cone.Sector.Probe.defect_eq_sub_inf («P» «Q» : I.Probe L «X») : P.defect «Q» = P.len
    -
    («P» ⊓ «Q»).len := by
  rw [Cone.Sector.Probe.defect, sub_eq_sub_iff_add_eq_add, Cone.Sector.Probe.len_sup_add_len_inf]

theorem _root_.LE.le.probeDefect_mono {P' Q' } : «P» ≤ P' → Q' ≤ «Q» → P.defect «Q» ≤ P'.defect Q'
    := by
  intro hp hq
  apply le_trans (b := P'.defect «Q»)
  exact sub_le_sub_right w LE.le.len_mono hp.sup_le_sup_right _ _
  simp only [Cone.Sector.Probe.defect_eq_sub_inf]
  exact sub_le_sub_left F LE.le.len_mono G inf_le_inf_left _ hq _

theorem _root_.Cone.Sector.Probe.defect_sup_right («P» «Q» «R»: I.Probe L «X»): («P» ⊔ «R»).defect
    («Q» ⊔ «R»)
    ≤ P.defect «Q»:= by
  convert le_rfl.probeDefect_mono («P» := «P») le_sup_left using 1
  rw [Cone.Sector.Probe.defect, Cone.Sector.Probe.defect, sup_assoc, sup_eq_right.mpr le_sup_right]
theorem _root_.LE.le.cap_nonneg : a.probeTap ≤ «P» → Z P.cap a := ν h sub_nonneg.mpr h.len_mono
theorem _root_.LE.le.defect_tap_right : a.probeTap ≤ «P» → P.defect a.probeTap = P.cap a := ν h
    h.probeDefect_of_ge

-- 188
theorem _root_.Cone.Sector.Probe.defect_triangle («P» «Q» «R»: I.Probe L «X»): P.defect «R» ≤
    P.defect «Q»
    + Q.defect «R»:= by
  apply le_of_sub_nonpos
  rw [sub_add_eq_sub_sub_swap, sub_nonpos, Cone.Sector.Probe.defect, Cone.Sector.Probe.defect,
      sub_sub_sub_cancel_right]
  exact le_sup_left.len_mono.sub_le_sub_right _ R P Cone.Sector.Probe.defect_sup_right _

-- 189
/-- Supply of probes is closed under approximation in defect. -/
theorem _root_.Ultrafilter.Series.World.Typed.has_of_approx : W.Typed I x → (Q ε
    OVal ε → E «Q» W.Has «Q» x ∧ P.defect «Q»
    ≤ «u».asymptoticConst ε) → W.Has «P» x :=
  by
  intro hx h
  rw [Ultrafilter.Series.World.has_iff]
  use hx, hx.1
  filter_upwards [W.eventually_root_le, hx.1, hx.2] with c hc r ht
  intro D _ _ Δ f he
  refine le_antisymm (Ultrafilter.Asymptotic.le_of_forall_le_add_const μ ε hε J) P Δ.inc_nonneg
  let receipt «Q» hq hd := h ε hε
  apply (Ultrafilter.Series.Raw.inc_le_port _ F ht.ext he <| (Ultrafilter.Series.World.has_iff.mp
      hq).2.eval hc r |>.ext
      he).trans
  rwa [← Cone.Sector.Probe.defect_mk, Cone.Sector.Probe.mk_rep, Cone.Sector.Probe.mk_rep, zero_add]

/-! ### Lengths of products -/

end
section
section
variable {ι «u» } {L : Ultrafilter.Series «u»} {«W» : L.World}
  {«X» Y «Z» : ι → Type}
  {A : Cone.Env.Each «X»} {«B» : Cone.Env.Each Y}
  {I} {a b c }
  {D : ι → Type} [Finite.Each D] [Nonempty.Each D]
  {H }
  {Γ : L.Ctx D}
section
theorem _root_.Ultrafilter.Series.Ctx.request_more (Γ : Ultrafilter.Series.Ctx ..) «p»
    (x : Q i D i →
    «X» i)
    (b : Q i Cone.PriceModel.Body F L.lab i _) :
    V Γ.more b request «p» x = X Γ.request «p» x more ν i b i |>.comap Prod.fst := by
  apply Ultrafilter.Series.Ctx.ext
  rfl
  funext
  simpa   using add_right_comm ..

variable {b : Q i Cone.PriceModel.Body F L.lab i F D i}
  (h : Γ.Free b)
include h

theorem _root_.Ultrafilter.Series.Ctx.Free.price_add c :
    (Γ.more ν i b i + c i).price = V Γ.more c price := by
  simpa  [Ultrafilter.Series.Ctx.more_more, add_comm _] using V h.ext F Γ.more_ext c price

theorem _root_.Ultrafilter.Series.Ctx.Free.charge «p» (x : Q i D i → «X» i) :
    V Γ.more b charge «p» x = Γ.charge «p» x := by
  change X V Γ.more b request «p» x price - _ - _ = _
  unfold Ultrafilter.Series.Ctx.charge Ultrafilter.Series.Ctx.inc
  rw [Ultrafilter.Series.Ctx.request_more, V h.ext Res Γ.request_ext price, h.price]
end
section

variable [Finite.Each «X»] [Nonempty.Each «X»]
    {«R» «S» : L.Read A} {b c : Q i Cone.PriceModel.Body F L.lab i F «X» i}

def _root_.Ultrafilter.Series.Read.Realizes («R» : L.Read A) (b : Q i Cone.PriceModel.Body F L.lab
    i <| «X» i)  :=
  ∀ ⦃D ⦄ [Finite.Each D] [Nonempty.Each D]
    ⦃Γ : L.Ctx D⦄ ⦃x ⦄,
    Γ.Assigns A x →
    Γ.eval «R» x = (Γ.more ν i b i |>.comap <| x i).price - Γ.price
variable {x}

/-- Can evaluate a sup by adding the realizing body first. -/
theorem _root_.Ultrafilter.Series.Read.Realizes.eval_sup (h : R.Realizes b) (hx : Γ.Assigns A x)
    «S» :
    Γ.eval («R» ⊔ «S») x =
      Γ.eval «R» x + (Γ.more ν i b i |>.comap <| x i).eval «S» x := by
  rw [sup_comm, hx.ctxEval_sup, h hx, w h hx.ext Res Γ.request_ext]
  simp  [← Function.comp_def, ← Cone.PriceModel.Body.comap_comap, ←
      Ultrafilter.Series.Ctx.request_more]
  unfold Ultrafilter.Series.Ctx.eval Ultrafilter.Series.Ctx.charge Ultrafilter.Series.Ctx.inc
      Ultrafilter.Series.Ctx.request
  abel

theorem _root_.Ultrafilter.Series.Read.realizes_bot : (⊥ : Ultrafilter.Series.Read L A).Realizes k
    0 := by
  intro D _ _ Γ x hx
  simp  [hx.eval_bot,  Γ.free_zero.price]

theorem _root_.Ultrafilter.Series.Read.Realizes.sup : R.Realizes b → S.Realizes c → («R» ⊔
    «S»).Realizes ν i b i + c i := by
  intro h «k» D _ _ Γ x hx
  rw [h.eval_sup hx, h hx, «k» (x := x) w hx.ext Γ.more_ext _, Ultrafilter.Series.Ctx.more_more]
  simp

theorem _root_.Ultrafilter.Series.Read.realizes_finset_sup {κ } {d : Finset κ}
    {«R» : κ → L.Read A} {b : κ → Q i Cone.PriceModel.Body ..} (h : J Local j d V «R» j Realizes <|
        b
        j) :
    d.sup «R» |>.Realizes (∑ j ∈  d, b j ·) := by
  classical
  induction d using Finset.induction
  simpa using Ultrafilter.Series.Read.realizes_bot ..
  rename_i j _ hj ih
  simp at h ⊢
  simpa [hj] using h.1.sup F ih h.2

theorem _root_.Ultrafilter.Series.Read.Realizes.cost : R.Realizes b → R.cost = «u».asymptoticMk ν i
    Cone.PriceModel.bodyTap _ 0 id
    + b i |>.cost <| A i :=
  by
  intro h
  rw [Ultrafilter.Series.Read.cost, h Res Ultrafilter.Series.assigns_base,
      Ultrafilter.Series.Ctx.price_base]
  simp
  rfl

theorem _root_.Ultrafilter.Series.Read.Realizes.comap [Finite.Each Y] [Nonempty.Each Y]
    (h : R.Realizes b) {f } (hf : tail i «u» V «B» i «Local» F A i <| f i) :
    (R.comap f : Ultrafilter.Series.Read L «B»).Realizes ν i b i |>.comap <| f i := by
  intro D _ _ Γ x hx
  erw [hx.eval_comap, h mk (V hx.1.and hf mono (by tauto)) hx.2.map f]
  simp  [ Function.comp_def]

theorem _root_.Ultrafilter.Series.Read.realizes_add_tap_zero_iff (f : Q i «X» i → Y i) :
    R.Realizes (ν i Cone.PriceModel.bodyTap _ 0 F f i + b i) ↔ R.Realizes b := by
  unfold Ultrafilter.Series.Read.Realizes
  congr! 6
  rename_i hx
  simp
  rw [← Ultrafilter.Series.Ctx.Free.price_add F hx.2.map f ν i b i |>.comap _]
  rfl
variable (h : R.Realizes b)
include h

def _root_.Ultrafilter.Series.Read.Realizes.add_tap_zero (f : Q i «X» i → Y i) :=
    Ultrafilter.Series.Read.realizes_add_tap_zero_iff f |>.mpr h

theorem _root_.Ultrafilter.Series.Read.Realizes.congr (hbc : tail i «u» b i = c i) : R.Realizes c
    := by
  intro D _ _ Γ x hx
  rw [h hx]
  congr 1
  exact Eq.price_congr rfl <| hbc.mono <| by simp_all

theorem _root_.Ultrafilter.Series.Read.Realizes.of_frame (he: Q ε OVal ε → tail i «u» V b i FrameLE
    F c i ε
    ∧ V c i FrameLE F b i ε) :
    R.Realizes c := by
  intro D _ _ Γ x hx
  rw [h hx]
  have «p» : Ultrafilter.Series.FLE .. := μ ε he' he ε he' |>.mono k And.left
  have : Ultrafilter.Series.FLE .. := μ ε he' he ε he' |>.mono k And.right
  congr 1
  exact le_antisymm G Eq.price_le_of_fle rfl w (ProbeCalculus.fle_eq F .of_forall k rfl).add
      p.comap x G Eq.price_le_of_fle rfl w (ProbeCalculus.fle_eq F .of_forall k rfl).add this.comap
      x

theorem _root_.Ultrafilter.Series.Read.Realizes.ub («k» : S.Realizes c) {d }
    (he : tail i «u» V b i FrameLE F c i <| d i) : R.UB «S» F «u».asymptoticMk d := by
  intro D _ _ Γ x hx
  rw [h hx, «k» hx, sub_add_eq_add_sub]
  gcongr
  apply Ultrafilter.Asymptotic.mk_mono
  filter_upwards [he, Γ.sep] with i hi hs
  exact hi.comap _ |>.add_left _ |>.cost _ F hs.add_right _ <| hs.add_right _

theorem _root_.Ultrafilter.Series.Read.Realizes.le : S.Realizes c → (tail i «u» b i ≤ c i) → «R» ≤
    «S» := by
  intro «k» he
  apply Ultrafilter.Series.Read.le_iff_ub_zero.mpr
  exact h.ub «k» <| he.mono k LE.le.frameLE_of_le
end
section
variable [Finite.Each Y] [AddCommGroup.Each Y]
  {b : Q i Cone.PriceModel.Body F L.lab i F Y i}

abbrev _root_.Ultrafilter.Series.probeCalculusValid.probeRequestOfBody :
    L.probeCalculusValid b → (Q i «X» i → Y i) → L.ProbeRequest «X» :=
  ν h .«mk» _ h.rawOfBody

theorem _root_.Ultrafilter.Series.Read.realizes_mk_ofBody [Finite.Each «X»] [Nonempty.Each «X»]
    (h : L.probeCalculusValid b) f :
    X Ultrafilter.Series.ProbeRequest.readMk A F h.probeRequestOfBody f Realizes ν i b i |>.comap
        <| f i := by
  intro D _ _ Γ x hx
  rw [hx.eval_mk]
  simp
  exact Γ.inc_ofBody h _
end
/-! ### Taps -/
section
variable {«X» Y : Type}

open scoped Classical in
/-- Encode the values of f in a finite abelian group even for infinite target. -/
def _root_.Function.tapCode : («X» → Y) → «X» → «X» → ZMod 2 := names f x z if f x = f z then 1
    else 0

theorem _root_.ProbeCalculus.tapCode_eq {f : «X» → Y} {x x' } : f.tapCode x = f.tapCode x' ↔ f x =
    f x' := by
  constructor
  intro h
  simpa [Function.tapCode] using h.congrFun x'
  exact ν h funext ν z by unfold Function.tapCode; simp_all
end
variable [Finite.Each «X»]

abbrev _root_.Ultrafilter.Series.ProbeRequest.tap (s : ι → Plane) (f : Q i «X» i → Y i) :
    L.ProbeRequest «X» :=
  Ultrafilter.Series.probeCalculusValid.probeRequestOfBody F ProbeCalculus.valid_tap s
      (Function.tapCode <| f ·)
variable [Nonempty.Each «X»]

def _root_.Plane.readTap (a : Plane) (f : Q i «X» i → Y i) : L.Read A :=
    Ultrafilter.Series.ProbeRequest.readMk A <| Ultrafilter.Series.ProbeRequest.tap
    G Function.const _ a f
section
variable {x}

theorem _root_.Ultrafilter.Series.World.sees_tap {f : Q i «X» i → Y i} :
    W.Sees (a.readTap f : Ultrafilter.Series.Read L A) x ↔
      W.Assigns A x ∧ W.At a μ i «w» f i <| x i «w» := by
  apply and_congr_right
  intro
  rw [Ultrafilter.Series.World.supplies_tap]
  constructor <;> intro h <;> exact h.of_factors F .of_forall k by simp [ProbeCalculus.tapCode_eq]
end
section
theorem _root_.Plane.realizes_tap a (f : Q i «X» i → Y i) :
    (a.readTap f : L.Read A) |>.Realizes (Cone.PriceModel.bodyTap _ a <| f ·) :=
        by
  refine Ultrafilter.Series.Read.realizes_mk_ofBody .. |>.congr
    <| .of_forall k J
  simp
  apply le_antisymm <;> apply Cone.PriceModel.Body.tap_mono <;> simp [ProbeCalculus.tapCode_eq]

@[simp] theorem _root_.Ultrafilter.Series.Read.tap_zero (f : Q i «X» i → Y i) : (Plane.readTap 0 f
    : L.Read A) = ⊥ := by
  apply Ultrafilter.Series.Read.ext
  intro «W» x hx
  simp [Ultrafilter.Series.World.sees_tap,  hx.zero.map f]

theorem _root_.Ultrafilter.Series.Read.cost_tap_atom a :
    (Plane.readTap a k id : Ultrafilter.Series.Read L (Cone.Sector.atom I <| «X» ·)).cost =
      «u».asymptoticMk ν i I.width (ν r Max.max F r.temp a 0) *
        Real.log w Nat.card «X» i := by
  rw [Plane.realizes_tap .. |>.cost]
  refine Ultrafilter.Asymptotic.mk_congr <| .of_forall ν i J
  beta_reduce
  rw [add_comm, ← Cone.PriceModel.Body.taps_singleton, ← Cone.PriceModel.Body.taps_singleton ..,
    ← Cone.PriceModel.Body.taps_union, Finset.singleton_union, P Cone.Costs.cost_atom _ Res
        Finset.insert_nonempty]
  simp [Cone.Sector.w,Cone.Sector.width]

variable [Finite.Each Y] [Nonempty.Each Y]
  {f : Q i Y i → «X» i}
    (hf : tail i «u» V «B» i «Local» F A i F f i)
include hf

end

/-! ### Raising a read -/

abbrev _root_.Ultrafilter.Series.ProbeRequest.shift («p» : L.ProbeRequest «X») (s : ι → Plane) :
    L.ProbeRequest «X» :=
  .«mk» _ F p.P.shift s p.f

/-- Raise the ticket and at the same time raise the letter. -/
def _root_.Ultrafilter.Series.Read.raise («R» : L.Read A) t   :=
  t.coneUp.readTap (k id) ⊔ Ultrafilter.Series.ProbeRequest.readMk A w R.rep.shift Real.coneUp t
section

variable {«R» : L.Read A} {x}

theorem _root_.LE.le.sees_raise {t } (ht : Z t) : W.Sees F R.raise t x ↔ (W.shift <| -Real.coneUp
    t).Sees «R» x := by
  rw [Ultrafilter.Series.Read.raise]
  conv_rhs => rw [← Ultrafilter.Series.Read.mk_rep «R»]
  let := W.shiftSeq <| -k Real.coneUp t
  rw [Ultrafilter.Series.World.sees_sup, Ultrafilter.Series.World.sees_tap,
      Ultrafilter.Series.World.sees_mk, Ultrafilter.Series.World.sees_mk, (by
    change this.Assigns .. ↔ _
    rw [Ultrafilter.Series.World.assigns_shift, neg_neg, Ultrafilter.Series.World.assigns_iff,
        and_assoc]
    exact and_congr_right k ⟨ν h ⟨Ultrafilter.Series.World.At.cool h k by simpa, h⟩, And.right⟩ :
        (W.shift
      _).Assigns .. ↔ W.Assigns .. ∧ W.At ..), and_and_and_comm, and_self, ← and_assoc]
  apply and_congr Iff.rfl
  change _ ↔ this.Supplies ..
  rw [← Ultrafilter.Series.World.supplies_shift («W» := W.shiftSeq _) ,
    Ultrafilter.Series.World.shiftSeq_shiftSeq, neg_add_cancel,
        Ultrafilter.Series.World.shiftSeq_zero]
end
section

theorem _root_.LE.le.cost_raise («R» : L.Read A) {t } : Z t → V R.raise t cost = R.cost +
    (t.coneUp.readTap k id : Ultrafilter.Series.Read L A).cost :=
  by
  intro ht
  let Γ := L.ctxBase A
  let s : ι → Plane := t.coneUp
  have := L.assigns_base A
  let b i := Cone.PriceModel.bodyTap F L.lab i t.coneUp w @id «X» i
  rw [Ultrafilter.Series.Read.raise, Ultrafilter.Series.Read.cost, Plane.realizes_tap ..
      |>.eval_sup this, add_comm]
  simp
  congr 1
  rw [Ultrafilter.Series.Ctx.Assigns.eval_mk (this.ext <| Γ.more_ext b : Γ.more b |>.Assigns A k
      id), (Ultrafilter.Series.Ctx.ext
    rfl <| by funext; simp [b,Γ,s,add_comm] : Γ.more b = V Γ.shift s more Γ.b),  (by
    change Γ.shift s |>.At ..
    simpa [Ultrafilter.Series.Ctx.at_shift] using this.2.cool <| .of_forall k k by
        simpa [s] : Γ.shift s |>.Free
      Γ.b).charge]
  exact Γ.inc_shift ..
end
/-! ### Bounds for taps -/
section
variable {«X» Y : Type}

end
variable {x}

-- 269
theorem _root_.Plane.eval_move_tap_le (hx : Γ.Assigns A x) a
    b {f }
    (hf : tail i «u» V A i Typed I <| f i) (c : Q i Y i → ℝ)
    (hc : tail i «u» ∀ s : Finset _, T s F Set _ ⊆ Set.range F f i →
        ∑ y ∈  s, Real.exp (-c i y) ≤ 1) :
    Γ.eval (a.readTap f : Ultrafilter.Series.Read L A) x ≤ Γ.eval (b.readTap f :
        Ultrafilter.Series.Read L A) x +
      «u».asymptoticMk ν i I.width (ν r Max.max (r.temp a - r.temp b) 0) *
          J C (∑' z, c i G f i G x i z) w Nat.card D i := by
  rw [a.realizes_tap f hx, b.realizes_tap f hx, sub_add_eq_add_sub]
  apply Ultrafilter.Asymptotic.mk_mono
  filter_upwards [Γ.sep, V hx.1.and hf mono μ i h h.2.comp h.1, hc] with i hg hi hc
  let := f i ∘ x i
  have := Cone.Costs.cost_taps_le F hg.add_right W Cone.PriceModel.bodyTap _ b this hi
    F Finset.singleton_nonempty b (by simp [add_assoc, this, Function.comp_def]) {a} _
    μ s hs hc s <| hs.trans <| Set.range_comp_subset_range ..
  rw [ Finset.union_comm, Finset.singleton_union,
      Cone.Sector.w_singleton, Cone.Sector.w_pair_sub] at this
  simp [Cone.Sector.w,Cone.Sector.width] at this ⊢
  exact Cone.Costs.cost_mono _ F hg.add_right _ F V hg.add_right _ add_right _ G add_le_add Res
      Cone.PriceModel.Body.le_add le_rfl R this

-- 270
theorem _root_.Plane.tap_ub a b {f : Q i «X» i → Y i} (hf :
    tail i «u» V A i Typed I <| f i) :
    (a.readTap f : Ultrafilter.Series.Read L A) |>.UB F b.readTap f F «u».asymptoticMk ν i I.width
        (ν r Max.max
        (r.temp a - r.temp b) 0) *
          Real.log V Set.range F f i ncard := by
  intro D _ _ Γ x hx
  simpa [tsum_const, mul_div_cancel_left₀, Nat.card_pos.ne'] using a.eval_move_tap_le hx b hf (μ
        i _ Real.log V Set.range F f i ncard) (by
    refine .of_forall names i s hs J
    have : T 0 ℝ < V Set.range F f i ncard
    exact_mod_cast Set.ncard_pos .. |>.mpr <| Set.range_nonempty _
    rw [Finset.sum_const, nsmul_eq_mul, Real.exp_neg, this.exp_log,
      ← div_eq_mul_inv, this.div_le_one]
    exact_mod_cast Set.ncard_le_ncard hs ..)

theorem _root_.Filter.Eventually.tap_bound a b {f } (hf : tail i «u» V A i Typed I <| f i)
    (c : Q i Y i → ℝ)
    (hc : tail i «u» ∀ s : Finset _, T s F Set _ ⊆ Set.range F f i →
        ∑ y ∈  s, Real.exp (-c i y) ≤ 1) :
    (a.readTap f : Ultrafilter.Series.Read L A) |>.Bound F b.readTap f F «u».asymptoticMk ν i
        I.width (ν r Max.max
        (r.temp a - r.temp b) 0) *
          J C (∑' x, c i G f i x) w Nat.card «X» i := by
  intro «T»
  have := L.assigns_base A
  rw [sup_comm .., sup_comm _ «T»]
  simp only [Ultrafilter.Series.Read.cost, this.ctxEval_sup,
      add_assoc]
  apply le_rfl.add_le_add
  refine le_trans (
    a.eval_move_tap_le F this.ext W Ultrafilter.Series.Ctx.request_ext _ T.rep _ b hf c hc) <|
        le_of_eq J
  congr 2
  ext i
  let := Fintype.ofFinite F «X» i
  let := Fintype.ofFinite F «T».rep.P.Y i
  simp [Fintype.sum_prod_type, ← Finset.mul_sum]
  field_simp
  simp
end

variable {ι} {«u» : Ultrafilter ι} {L : «u».Series}
  {«X» Y : ι → Type} {A : Cone.Env.Each «X»} {a b c D} [Finite.Each D] [Nonempty.Each D] {Γ :
      L.Ctx D}

/-- Keep the port, seed and wiring of a request, and install another valid body. -/
abbrev _root_.Ultrafilter.Series.ProbeRequest.rebody («p» : L.ProbeRequest «X»)
    {b : Q i Cone.PriceModel.Body _ <| p.Y i × p.P.Y i} (h : L.probeCalculusValid b) :
        L.ProbeRequest «X» :=
  .«mk» _ {p.P with b , valid := h} p.f

/-! ### Interpolation -/

theorem _root_.ProbeCalculus.mix_eq (t : ℝ) (x : «u».Asymptotic) :
    C 1 t • x + t • x = x := by rw [← add_smul, sub_add_cancel, one_smul]

section
variable [Finite.Each «X»] [Nonempty.Each «X»]
  {R₀ R₁ Rm S₀ S₁ Sm : L.Read A} {t}

/-- Interpolate the actual requests. The endpoints and interpolant share the same port,
seed environment and wiring. Only the body changes. -/
structure _root_.Ultrafilter.Series.Read.Blend t R₀ R₁ Rm where
  «p» : Ultrafilter.Series.ProbeRequest ..
  (b₁ bm : Q i Cone.PriceModel.Body _ <| p.Y i × p.P.Y i)
  v₁ : L.probeCalculusValid b₁
  vm : L.probeCalculusValid bm
  e₀ : R₀ = p.readMk A
  e₁ : R₁ = Ultrafilter.Series.ProbeRequest.readMk A F p.rebody v₁
  em : Rm = Ultrafilter.Series.ProbeRequest.readMk A F p.rebody vm
  slide : tail i «u» Cone.PriceModel.Body.Slide t F p.P.b i F b₁ i <| bm i
  «fee» : V p.rebody vm P.seed.price =
    C 1 t • p.P.seed.price + t • V p.rebody v₁ P.seed.price

def _root_.Ultrafilter.Series.Read.Interp t  (R₀ R₁ Rm : L.Read A)  :=
  Q ε OVal ε →
    ∃ S₀ S₁ Sm , Nonempty (Ultrafilter.Series.Read.Blend t S₀ S₁ Sm) ∧
      S₀.UB R₀ F «u».asymptoticConst ε ∧ S₁.UB R₁ F «u».asymptoticConst ε ∧
      Rm.UB Sm F «u».asymptoticConst ε
variable {x}

theorem _root_.Ultrafilter.Series.Read.Interp.eval : R₀.Interp t R₁ Rm → t ∈ Set.Icc 0 1 →
    Γ.Assigns A x → Γ.eval Rm x ≤
    C 1 t • Γ.eval R₀ x + t • Γ.eval R₁ x :=
  by
  intro h ht hx
  apply Ultrafilter.Asymptotic.le_of_forall_le_add_const
  intro ε hε
  let receipt S₀ S₁ receipt Sm ⟨«k»⟩ receipt h₀ h₁ hm := h _ hε.half_pos
  apply hm hx |>.trans
  have : Γ.eval Sm x ≤ C 1 t • Γ.eval S₀ x + t • Γ.eval S₁ x
  simp  [k.e₀, k.e₁, k.em]
  simp only [hx.eval_mk,  Ultrafilter.Series.Ctx.inc, smul_sub, sub_add_sub_comm,
      ProbeCalculus.mix_eq, k.fee]
  gcongr
  simp [Ultrafilter.Series.Ctx.price]
  apply Ultrafilter.Asymptotic.mk_mono
  filter_upwards [k.slide, X Γ.request k.p x sep, X Γ.request F k.p.rebody k.v₁ x sep, X Γ.request
      F k.p.rebody k.vm x sep] with i hi h₀ h₁ hm
  exact Cone.Costs.cost_slide _ (by tauto) ht h₀ h₁ hm
  have := this.trans <| add_le_add
    G smul_le_smul_of_nonneg_left F h₀ hx F sub_nonneg.mpr ht.2
    <| smul_le_smul_of_nonneg_left F h₁ hx ht.1
  rw [smul_add, smul_add, add_add_add_comm, ProbeCalculus.mix_eq] at this
  apply V this.add_le_add le_rfl trans
  rw [add_assoc, ← map_add, add_halves]

theorem _root_.Ultrafilter.Series.Read.Blend.interp : R₀.Blend t R₁ Rm → R₀.Interp t R₁ Rm := by
  intro h ε hε
  refine ⟨_,_,_,.intro h,J,J,J⟩
  all_goals exact V Ultrafilter.Series.Read.ub_refl _ weaken F
      Ultrafilter.Asymptotic.const_nonneg.mpr hε.le

theorem _root_.Real.blend_refl t («R» : L.Read A) : Nonempty W «R».Blend t «R» «R» := .intro
    ⟨R.rep, _, _,
  R.rep.P.valid, R.rep.P.valid, Ultrafilter.Series.Read.mk_rep _ |>.symm,
      Ultrafilter.Series.Read.mk_rep _ |>.symm,
    Ultrafilter.Series.Read.mk_rep _ |>.symm, .of_forall k .refl _, ProbeCalculus.mix_eq .. |>.symm⟩
variable (h : R₀.Interp t R₁ Rm) (ht : t ∈ Set.Icc 0 1)

include h ht in
theorem _root_.Ultrafilter.Series.Read.Interp.cost :
    Rm.cost ≤ C 1 t • R₀.cost + t • R₁.cost := h.eval ht Res Ultrafilter.Series.assigns_base

theorem _root_.Ultrafilter.Series.Read.Interp.mono : R₀.Interp t R₁ Rm → R₀ ≤ S₀ → R₁ ≤ S₁ → Sm ≤
    Rm → S₀.Interp t S₁ Sm := by
  intro h h₀ h₁ hm ε hε
  let receipt _ _ receipt _ «k» receipt k₀ k₁ km := h ε hε
  exact ⟨_,_,_, «k», k₀.mono le_rfl h₀, k₁.mono le_rfl h₁, km.mono hm le_rfl⟩

def _root_.Membership.mem.interpLe_sup : Rm ≤ R₀ ⊔ R₁ := by
  apply Ultrafilter.Series.Read.le_of_eval
  intro D _ _ Γ x hx he
  simpa  [he] using
    h.mono (S₀ := R₀ ⊔ R₁) (S₁ := R₀ ⊔ R₁) le_sup_left le_sup_right le_rfl |>.eval ht hx
theorem _root_.Real.interp_refl t («R» : L.Read A) : «R».Interp t «R» «R» := Real.blend_refl ..
    |>.some.interp

theorem _root_.Ultrafilter.Series.Read.Interp.sup : R₀.Interp t R₁ Rm → S₀.Interp t S₁ Sm →
    Ultrafilter.Series.Read.Interp t (R₀ ⊔ S₀) (R₁ ⊔ S₁)
    (Rm ⊔ Sm) :=
  by
  intro h «k» ε hε
  let receipt _ _ receipt _ ⟨bh⟩ receipt h₀ h₁ hm := h _ hε.half_pos
  let receipt _ _ receipt _ ⟨bk⟩ receipt k₀ k₁ km := «k» _ hε.half_pos
  rw [← add_halves ε, map_add]
  exact ⟨_,_,_, by
    let q := bh.p.rebody bh.v₁ |>.join <| bk.p.rebody bk.v₁
    let := bh.p.rebody bh.vm |>.join <| bk.p.rebody bk.vm
    refine .intro ⟨bh.p.join bk.p, _, _, q.P.valid, this.P.valid, J, J, J, J, J⟩
    exact G bh.e₀.congrArg₂ _ bk.e₀ R Ultrafilter.Series.Read.mk_join.symm
    exact G bh.e₁.congrArg₂ _ bk.e₁ R Ultrafilter.Series.Read.mk_join.symm
    exact G bh.em.congrArg₂ _ bk.em R Ultrafilter.Series.Read.mk_join.symm
    exact V bh.slide.and bk.slide mono <| by tauto
    change this.P.seed.price = _ + t • q.P.seed.price
    simp  [this, q,  Ultrafilter.Series.Raw.seed_price_prod, bh.fee, bk.fee]
    grind, h₀.sup k₀, h₁.sup k₁, hm.sup km⟩

theorem _root_.Ultrafilter.Series.Read.interp_finset_sup {κ } {d : Finset κ} {R₀ R₁ Rm : κ → L.Read
    A}
    (h: J Local j d Ultrafilter.Series.Read.Interp t F R₀ j F R₁ j <| Rm j) :
        Ultrafilter.Series.Read.Interp t F d.sup R₀ F d.sup R₁ <| d.sup Rm := by
  classical
  induction d using Finset.induction
  simpa using t.interp_refl _
  rename_i j _ _ ih
  simp at h ⊢
  exact h.1.sup F ih h.2

-- 296
theorem _root_.Ultrafilter.Series.Read.interp_tap (f : Q i «X» i → Y i) : c = C 1 t • a + t • b →
    Ultrafilter.Series.Read.Interp t (a.readTap f : Ultrafilter.Series.Read L
    A) F b.readTap f G Plane.readTap c f := by
  rintro rfl
  refine Ultrafilter.Series.Read.Blend.interp ⟨_, _, _, _, _, rfl, rfl, rfl, by
      simp [Plane.slide_tap], J⟩
  have e (a : Plane) := Ultrafilter.Series.Raw.seed_price_ofBody (L := L) («X» := ν i «X» i → ZMod
      2) F ProbeCalculus.valid_tap a
  simp_all
end
end

section

variable {ι } {«u»} {L : Ultrafilter.Series «u»} {«W» : L.World}
  {«X»  : ι → Type}
  {A : Cone.Env.Each «X»}
  {«C» I «J»} {a b  : Plane} {s t }
  {x  : W.Val «X»}  [Finite.Each «X»] [AddCommGroup.Each «X»]
section
variable {b : Q i Cone.PriceModel.Body F L.lab i F «X» i}

/-- Seedless port context. -/
def _root_.Cone.Sector.naked (I : Cone.Sector) (h : L.probeCalculusValid b) : L.Ctx «X» where
  A i := I.atom _
  b
  sep := h.valid_sep

theorem _root_.Ultrafilter.Series.Raw.naked_iso I (h : L.probeCalculusValid b) :
    X Cone.Sector.naked I h Iso F h.rawOfBody.port I k Equiv.prodPUnit _ := ⟨.of_forall k k k k
        mk And.left by tauto,
    .of_forall k rfl⟩
end
section
section
variable {b : Q i Cone.PriceModel.Body F L.lab i F «X» i}

theorem _root_.Ultrafilter.Series.probeCalculusValid.len_ofBody I : L.probeCalculusValid b → X
    L.probeOfBody I b len = «u».asymptoticMk ν i V b i cost F I.atom _ :=
  by
  intro h
  rw [← h.mk_ofBody, Cone.Sector.Probe.len_mk, Ultrafilter.Series.Raw.len,
      Ultrafilter.Series.Raw.naked_iso .. |>.price, Ultrafilter.Series.Raw.seed_price_ofBody,
      sub_zero]
  rfl

end

abbrev _root_.Ultrafilter.Series.tapPort (L : «u».Series) (I : Cone.Sector) «X»
    [Finite.Each «X»] [AddCommGroup.Each «X»] (s : ι → Plane) : L.Ctx «X» :=
  I.naked F ProbeCalculus.valid_tap s

-- 316
theorem _root_.Cone.Sector.defect_mk_tap I «P» s :
    X Cone.Sector.probeMk I «P» defect F Cone.Sector.Probe.tapSeq s = (Ultrafilter.Series.tapPort L
        I «X» s).inc «P» k id := by
  rw [Cone.Sector.Probe.tapSeq, Cone.Sector.Probe.defect_mk]
  exact Ultrafilter.Series.Raw.naked_iso .. |>.inc «P» k id
section
variable {a b : ι → Plane}

-- 319
theorem _root_.Cone.Sector.Probe.len_tapSeq a :
    (Cone.Sector.Probe.tapSeq a : Cone.Sector.Probe L I «X»).len =
      «u».asymptoticMk ν i I.dot F a i * Real.log w Nat.card «X» i := by
  rw [Cone.Sector.Probe.tapSeq, Ultrafilter.Series.probeCalculusValid.mk_ofBody F
      ProbeCalculus.valid_tap a, Ultrafilter.Series.probeCalculusValid.len_ofBody _ <|
      ProbeCalculus.valid_tap a]
  refine congrArg _ <| funext ν i J
  rw [Cone.Costs.drift_tap, ProbeCalculus.drift_atom <| L.lab i]

-- 320
theorem _root_.Cone.Sector.Probe.defect_tapSeq a b :
    (Cone.Sector.Probe.tapSeq a : Cone.Sector.Probe L I «X»).defect F Cone.Sector.Probe.tapSeq b =
      «u».asymptoticMk ν i I.width (ν r Max.max (r.temp F a i - r.temp F b i) 0)
          * Real.log w Nat.card «X» i:= by
  rw [Cone.Sector.Probe.tapSeq, Cone.Sector.defect_mk_tap]
  simp only [Ultrafilter.Series.Raw.tap, Ultrafilter.Series.Ctx.inc_ofBody]
  refine congrArg _ <| funext ν i J
  simp  [ Cone.Sector.naked]
  have := Cone.PriceModel.Body.taps_union F L.lab i {a i} {b i} w @id «X» i
  simp [Cone.Sector.w,Cone.Sector.width] at this
  rw [add_comm, ← this, P Cone.Costs.cost_atom _ Res Finset.insert_nonempty,
    Cone.Costs.drift_tap, ProbeCalculus.drift_atom <| L.lab i, ← sub_mul, Cone.Sector.w_pair_sub,
    ]
  simp [Cone.Sector.w,Cone.Sector.width]

theorem _root_.Filter.Eventually.tapSeq_mono
    (h : tail i «u» J Local r I r.temp F a i ≤ r.temp F b i)
    :
    (Cone.Sector.Probe.tapSeq a : Cone.Sector.Probe L I «X») ≤ Cone.Sector.Probe.tapSeq b := by
  intro «W» x
  rw [Ultrafilter.Series.World.has_tapSeq, Ultrafilter.Series.World.has_tapSeq]
  exact ν «k» mk «k».1 mk «k».2.1 «k».2.2.and «k».1.2 |>.mono μ _ hc hc.1.cool_typed hc.2 h
end

theorem _root_.Cone.Sector.Probe.len_tap a :
    (Plane.probeTap a : Cone.Sector.Probe L I «X»).len =
      «u».asymptoticMk ν i I.dot a * Real.log w Nat.card «X» i := Cone.Sector.Probe.len_tapSeq _

theorem _root_.Cone.Sector.Probe.tap_mono (h : J Local r I r.temp a ≤ r.temp b) : (a.probeTap :
    Cone.Sector.Probe L I «X») ≤ b.probeTap :=
  Filter.Eventually.tapSeq_mono h

@[simp] theorem _root_.Cone.Sector.Probe.len_tap_zero : (Plane.probeTap 0 : Cone.Sector.Probe L I
    «X»).len = 0 := by
  simp [Cone.Sector.Probe.len_tap]
  rfl
variable («P» : Cone.Sector.Probe L I «X»)
@[simp] theorem _root_.Cone.Sector.Probe.cap_zero : P.cap 0 = P.len := by
    simp [Cone.Sector.Probe.cap]

theorem _root_.Cone.Sector.Probe.exists_tapSeq_le : ∃ t : ι → ℝ, Cone.Sector.Probe.tapSeq
    (Real.coneUp <| t ·) ≤ «P» := by
  obtain ⟨«P»,rfl⟩ := «P».mk_surjective
  let mk t ht := P.port I |>.exists_at
  use t, Cone.Sector.Probe.port_inc_eq_zero («P» := Ultrafilter.Series.Raw.tap _) V
      Ultrafilter.Series.Ctx.supplies_tap.mpr F ht.map _ inc

theorem _root_.Cone.Sector.Probe.exists_le_tapSeq : ∃ t : ι → ℝ, «P» ≤ Cone.Sector.Probe.tapSeq
    (Real.coneUp <| t ·) := by
  obtain ⟨«P»,rfl⟩ := «P».mk_surjective
  obtain ⟨t,ht⟩ := P.exists_high_var _
  use t, Cone.Sector.Probe.mk_le_mk («Q» := Ultrafilter.Series.Raw.tap _).mpr fun _ _ _ _ _ hx hs
      => ht hx <| Ultrafilter.Series.Ctx.supplies_tap.mp hs
end
section
omit [Finite.Each «X»] [AddCommGroup.Each «X»]

theorem _root_.Ultrafilter.Series.World.Assigns.assigns_shift_iff (hx : W.Assigns
    A x) : V W.shift a Assigns A x ↔ W.At (-a) x :=
  Ultrafilter.Series.World.assigns_shift (s := Function.const _ a) R and_iff_right hx.loc
end

/-! ### Shift identities -/

variable {«P» «Q» : Cone.Sector.Probe L I «X»}
section

/-- Compare against a shifted probe in the shifted world. -/
theorem _root_.Cone.Sector.Probe.eq_shiftSeq (h : ∀ («W» : L.World) (x : W.Val «X»),
    V W.shiftSeq s Has «P» x ↔ W.Has «Q» x) :
    «P» = Q.shiftSeq s := by
  apply Cone.Sector.Probe.ext
  intro «W» x
  obtain ⟨«W»,rfl⟩ := s.shiftSeq_surjective «W»
  rw [Ultrafilter.Series.World.has_shiftSeq,h]
section
variable {a  : ι → Plane}
section
variable («P» )

@[simp] theorem _root_.Cone.Sector.Probe.shiftSeq_zero : P.shiftSeq 0 = «P» := by
  obtain ⟨«P»,rfl⟩ := «P».mk_surjective
  rw [← Cone.Sector.Probe.mk_shift, Ultrafilter.Series.Raw.shift_zero]

theorem _root_.Cone.Sector.Probe.shiftSeq_shiftSeq a b :
    V P.shiftSeq a shiftSeq b = P.shiftSeq B a b := by
  obtain ⟨«P»,rfl⟩ := «P».mk_surjective
  rw [← Cone.Sector.Probe.mk_shift, ← Cone.Sector.Probe.mk_shift,
      Ultrafilter.Series.Raw.shift_shift, Cone.Sector.Probe.mk_shift]
end

theorem _root_.Cone.Sector.Probe.shiftSeq_tapSeq a b : (Cone.Sector.Probe.tapSeq a :
    Cone.Sector.Probe L I «X»).shiftSeq b = Cone.Sector.Probe.tapSeq B a b := by
  refine Cone.Sector.Probe.eq_shiftSeq J |>.symm
  simp_all [Ultrafilter.Series.World.has_tapSeq,  Ultrafilter.Series.World.shiftSeq_atSeq]

@[simp] theorem _root_.Cone.Sector.Probe.defect_shiftSeq («P» «Q» : I.Probe L «X») a :
    V P.shiftSeq a defect F Q.shiftSeq a = P.defect «Q» := by
  obtain ⟨«P»,rfl⟩ := «P».mk_surjective
  obtain ⟨«Q»,rfl⟩ := «Q».mk_surjective
  simp only [← Cone.Sector.Probe.mk_shift, Cone.Sector.Probe.defect_mk, Cone.Sector.Probe.defect_mk]
  exact Q.port I |>.inc_shift ..

@[simp] theorem _root_.Cone.Sector.Probe.shiftSeq_le_shiftSeq_iff : P.shiftSeq a ≤ Q.shiftSeq a ↔
    «P» ≤ «Q» := by
  rw [← Cone.Sector.Probe.defect_eq_zero, Cone.Sector.Probe.defect_shiftSeq,
      Cone.Sector.Probe.defect_eq_zero]

theorem _root_.Cone.Sector.Probe.defect_sub_defect («P» «Q»: I.Probe L «X»): P.defect «Q» -
    Q.defect «P» = P.len - Q.len:= by
  simp [Cone.Sector.Probe.defect, sup_comm]
end
section
variable («P» )
@[simp] theorem _root_.Cone.Sector.Probe.shift_zero : P.shift 0 = «P» := «P».shiftSeq_zero

theorem _root_.Cone.Sector.Probe.shift_tap a b : (Plane.probeTap a : Cone.Sector.Probe L I
    «X»).shift b = Plane.probeTap B a b := Cone.Sector.Probe.shiftSeq_tapSeq ..

theorem _root_.Cone.Sector.Probe.len_shift a :
    V P.shift a len = P.len + (Plane.probeTap a : Cone.Sector.Probe L I «X»).len := by
  rw [← zero_add a, ← Cone.Sector.Probe.shift_tap,  ← sub_eq_iff_eq_add, ←
      Cone.Sector.Probe.defect_sub_defect]
  simp  [Cone.Sector.Probe.shift,  Cone.Sector.Probe.defect_sub_defect]
end
variable («P» «Q» )

@[simp] theorem _root_.Cone.Sector.Probe.defect_shift a :
    V P.shift a defect F Q.shift a = P.defect «Q» := Cone.Sector.Probe.defect_shiftSeq ..

variable {«P» «Q»} in
@[simp] theorem _root_.Cone.Sector.Probe.shift_le_shift_iff : P.shift a ≤ Q.shift a ↔ «P» ≤ «Q» :=
    Cone.Sector.Probe.shiftSeq_le_shiftSeq_iff

theorem _root_.Cone.Sector.Probe.shift_sup a : («P» ⊔ «Q»).shift a = P.shift a ⊔ Q.shift a := by
  refine Cone.Sector.Probe.eq_shiftSeq  J |>.symm
  simp_all [Cone.Sector.Probe.shift,  Ultrafilter.Series.World.has_shiftSeq]

end

/-! ### Displacement -/

/-- Data at one index suffice for this pointwise representative of defect. -/
def _root_.Cone.Sector.defectAt (I : Cone.Sector) («P» «Q» : L.Raw «X») (i : ι)  :=
  let := V I.atom _ prod F Q.B i
  (V Q.b i comap Prod.fst + V P.b i comap
    fun z : («X» i × Q.Y i) × P.Y i => (z.1.1,z.2)).cost w this.prod P.B i -
    V Q.b i cost this - (V P.b i comap ν y fee 0 y).cost F P.B i
section
theorem _root_.Cone.Sector.Probe.defect_eq_mk I («P» «Q» : L.Raw «X») :
    V I.probeMk «P» defect F I.probeMk «Q» = «u».asymptoticMk W Cone.Sector.defectAt I «P» «Q» := by
  rw [Cone.Sector.Probe.defect_mk, Ultrafilter.Series.Ctx.inc]
  rfl

theorem _root_.Cone.Sector.Probe.displacement_le («P» «Q» : I.Probe L «X») s :
    V P.shiftSeq s defect «P» ≤ V Q.shiftSeq s defect «Q» := by
  let v (t : ι → ℝ) := ν i t i • s i
  let «F» t := V P.shiftSeq F v t defect «P» - V Q.shiftSeq F v t defect «Q»
  have : «F» 0 = 0
  simp [«F», v, ← Pi.zero_def]
  suffices «F» 1 ≤ «F» 0 by simpa [«F», v, ← Pi.zero_def]
  apply P zero_le_one.ray_bound _
  unfold «F»
  obtain ⟨«P»,rfl⟩ := «P».mk_surjective
  obtain ⟨«Q»,rfl⟩ := «Q».mk_surjective
  use μ i r I.defectAt w P.shift v r «P» i -
                     I.defectAt w Q.shift v r «Q» i
  intro
  simp only [← Cone.Sector.Probe.mk_shift, Cone.Sector.Probe.defect_eq_mk]
  rfl
  intro t _
  rw [this, zero_add]
  unfold «F»
  rw [sub_add_sub_comm,(funext k add_smul .. : v B t t = v t + v t)]
  refine sub_le_sub (by
    rw [← zero_add <| V P.shiftSeq B F v t F v t defect «P», ← «P».defect_self]
    obtain ⟨«P»,rfl⟩ := «P».mk_surjective
    simp only [← Cone.Sector.Probe.mk_shift, Cone.Sector.Probe.defect_mk,
        Ultrafilter.Series.Ctx.inc, Ultrafilter.Series.Raw.seed_shift, sub_add_sub_comm]
    refine sub_le_sub G sub_le_sub J le_rfl (Ultrafilter.Series.Ctx.price_shift_double ..).ge
    refine P Ultrafilter.Series.Ctx.price_mid _ rfl rfl <| .of_forall ν
    exact Cone.PriceModel.Body.Slide.refl _ |>.add <| ProbeCalculus.slide_mid_shift .. |>.comap
        _) <| Cone.Sector.Probe.defect_triangle _ w Q.shiftSeq v t _ |>.trans J
  rw [← Cone.Sector.Probe.shiftSeq_shiftSeq, Cone.Sector.Probe.defect_shiftSeq]
  use P.defect «Q» + Q.defect «P», .of_forall ν t J
  rw [sub_le_iff_le_add, add_right_comm, add_assoc]
  refine P Cone.Sector.Probe.defect_triangle _ R add_le_add (Cone.Sector.Probe.defect_shiftSeq
      ..).le F P Cone.Sector.Probe.defect_triangle _
variable («P» )

theorem _root_.Cone.Sector.Probe.shiftSeq_mono {a b }
    (h : tail i «u» J Local r I r.temp F a i ≤ r.temp F b i) : P.shiftSeq a ≤ P.shiftSeq b := by
  have := Cone.Sector.Probe.displacement_le F P.shiftSeq b F Cone.Sector.Probe.tapSeq b <| a-b
  rw [Cone.Sector.Probe.shiftSeq_shiftSeq, Cone.Sector.Probe.shiftSeq_tapSeq, add_sub_cancel,
      Cone.Sector.Probe.defect_eq_zero.mpr h.tapSeq_mono] at this
  exact Cone.Sector.Probe.defect_eq_zero.mp F this.antisymm P Cone.Sector.Probe.defect_nonneg

theorem _root_.Cone.Sector.Probe.shift_mono (h : J Local r I r.temp a ≤ r.temp b) : P.shift a ≤
    P.shift b :=
  P.shiftSeq_mono h
end

/-! ### Completeness -/

end
section

variable {ι «u»} {L : Ultrafilter.Series «u»} {«W» : L.World}
  {«X» Y : ι → Type}
  {I «J» «K» a b c s t x y} [Finite.Each «X»] [AddCommGroup.Each «X»]
  [Finite.Each Y] [AddCommGroup.Each Y]
section

variable {«P» «Q»  : Cone.Sector.Probe L I «X»}
variable (f : Q i «X» i →+ Y i) («F» «G» : I.Probe L Y)
theorem _root_.Plane.tap_le_pull a : a.probeTap ≤ F.pull a f
    := Cone.Sector.Probe.le_iff.mpr names _ _ h Ultrafilter.Series.World.has_pull.mp h

theorem _root_.Plane.pull_tap a :
    (Plane.probeTap a : Cone.Sector.Probe L I Y).pull a f = a.probeTap := by
  apply le_antisymm _ G a.tap_le_pull f _
  intro «W» x hx
  let mk ht ha := Ultrafilter.Series.World.has_tap.mp hx
  exact Ultrafilter.Series.World.has_pull.mpr mk hx Ultrafilter.Series.World.has_tap.mpr mk F
      ht.map _ ha.map _

theorem _root_.Cone.Sector.Probe.pull_sup a : («F» ⊔ «G»).pull a f = F.pull a f ⊔ G.pull a f := by
  apply Cone.Sector.Probe.ext
  intro _ _
  simp only [Ultrafilter.Series.World.has_pull, Ultrafilter.Series.World.has_sup]
  tauto

theorem _root_.LE.le.probePull_mono {«F» «G» : I.Probe L Y} : «F» ≤ «G» → F.pull a f ≤ G.pull a f
    := by
  intro h
  rw [← sup_eq_right, ← Cone.Sector.Probe.pull_sup, sup_eq_right.mpr h]

theorem _root_.Cone.Sector.Probe.shift_pull a b : X F.pull a f shift b = V F.shift b pull B a b f
    := by
  refine Cone.Sector.Probe.eq_shiftSeq J |>.symm
  intro «W» x
  change (W.shift b).Has .. ↔ _
  rw [Ultrafilter.Series.World.has_pull, ← Cone.Sector.Probe.shift_tap,
      Ultrafilter.Series.World.has_shift, Ultrafilter.Series.World.has_shift,
      Ultrafilter.Series.World.has_pull]

theorem _root_.Cone.Sector.Probe.pull_raise (h : J Local r I r.temp a ≤ r.temp b) : F.pull b f =
    F.pull a f ⊔ b.probeTap := by
  apply Cone.Sector.Probe.ext
  intro _ _
  rw [Ultrafilter.Series.World.has_pull, Ultrafilter.Series.World.has_sup,
      Ultrafilter.Series.World.has_pull]
  use ν «k» ⟨mk w «k».1.mono Cone.Sector.Probe.tap_mono h «k».2,«k».1⟩, ν «k» mk «k».2 «k».1.2

-- 393
theorem _root_.Cone.Sector.Probe.transfer_le «P»: F.transfer f «P»
    ≤ «F»:= names _ _ hx Ultrafilter.Series.World.has_transfer .. |>.mpr receipt 0
        Ultrafilter.Series.World.has_zero by simpa
section
variable (h : Plane.probeTap a ≤ «P»)
include h

-- 397
theorem _root_.LE.le.len_transfer : X F.transfer f «P» len = F.len - X F.pull a f defect «P» := by
  rw [Cone.Sector.Probe.transfer, Cone.Sector.Probe.defect, (by
    apply Cone.Sector.Probe.ext
    intro «W» x
    rw [Ultrafilter.Series.World.has_sup, Ultrafilter.Series.World.has_pull, le_rfl.has_ask]
    tauto: F.pull .. ⊔ «P»
        = P.ask «F» f),
      sub_sub_eq_add_sub, eq_sub_iff_add_eq, add_comm, P Cone.Sector.Probe.len_ask_add_tr _ le_rfl,
          add_comm]

theorem _root_.LE.le.pull_transfer : X F.transfer f «P» pull a f = «P» ⊓ F.pull a f := by
  apply Cone.Sector.Probe.ext
  intro «W» x
  simp only [Ultrafilter.Series.World.has_pull, Ultrafilter.Series.World.has_transfer,
      Ultrafilter.Series.World.has_inf, Pi.sub_apply, map_sub]
  constructor
  intro mk hx receipt z hz hf
  use z, hz, hx.sub <| hz.mono h
  intro receipt z hz hg
  exact ⟨by simpa using hg.1.add <| hz.mono h, z, hz, hg.2⟩

-- 399
-- 399
theorem _root_.LE.le.le_transfer_iff : «G» ≤ F.transfer f «P» ↔ «G» ≤ «F» ∧ G.pull a f ≤ «P» := by
  constructor
  intro «k»
  use k.trans G «F».transfer_le f «P», V «k».probePull_mono f trans J
  exact h.pull_transfer f «F» ▸ inf_le_left
  intro mk h₁ h₂
  intro «W» y
  rw [Ultrafilter.Series.World.has_transfer]
  intro receipt x hx hy
  have := hx.mono h₂
  rw [Ultrafilter.Series.World.has_pull] at this
  simpa [Ultrafilter.Series.World.send, Pi.sub_def, Pi.add_def] using hy.mono h₁ |>.add this.2
end

theorem _root_.Cone.Sector.Probe.defect_pull_le a : X F.pull a f defect G G.pull a f ≤ F.defect «G»
    := by
  have ht := a.tap_le_pull f «G»
  have := LE.le.len_mono <| ht.le_transfer_iff f «F» _ |>.mpr mk inf_le_left
      inf_le_right.probePull_mono f
  rw [ht.len_transfer f «F», le_sub_comm] at this
  rwa [«F».defect_eq_sub_inf «G»]
section
variable (h : Plane.probeTap a ≤ «F»)
include h

theorem _root_.Cone.Sector.Probe.cap_pull_le : X F.pull a f «cap» a ≤ F.cap a := by
  rw [← LE.le.defect_tap_right G a.tap_le_pull f «F», ← h.defect_tap_right, ← a.pull_tap f]
  exact P P Cone.Sector.Probe.defect_pull_le

theorem _root_.LE.le.cap_pull_of_surjective (hf : tail i «u» Function.Surjective <| f i) :
    X F.pull a f «cap» a = F.cap a := by
  have := le_rfl.len_transfer f «F» (a := a)
  rw [(by
    apply le_antisymm _ <| le_rfl.le_transfer_iff f «F» _ |>.mpr mk h
        Plane.pull_tap .. |>.le
    intro «W» y hy
    rw [Ultrafilter.Series.World.has_transfer]
    let := (Function.invFun <| f ·)
    let mk ht ha := Ultrafilter.Series.World.has_tap.mp hy
    refine receipt _ (Ultrafilter.Series.World.has_tap.mpr mk F ht.map this ha.map this)
        Ultrafilter.Series.World.has_zero.congr J
    filter_upwards [hf] with i hi
    funext
    rw [Function.rightInverse_invFun hi, sub_self]
    rfl : ), LE.le.defect_tap_right G a.tap_le_pull f «F»] at this
  change _ = F.len - a.probeTap.len
  rw [this, sub_sub_cancel]
end

/-! ### Restriction to a subsector -/
section
variable («P» )
@[simp] theorem _root_.Cone.Sector.Probe.res_self : P.res I = «P» := «P».mk_rep

theorem _root_.LE.le.res_res : «J» ≤ I → «K» ≤ «J» → V P.res «J» res «K» = P.res «K» := by
  intro h «k»
  apply Cone.Sector.Probe.ext
  intro _ _
  rw [«k».has_res, h.has_res, LE.le.has_res <| k.trans h]
  use by tauto, ν x receipt x.1 F x.1.mono «k» x.2
end

theorem _root_.LE.le.res_mono : «J» ≤ I → «P» ≤ «Q» → P.res «J» ≤ Q.res «J» := by
  intro h hle «W» x
  rw [h.has_res, h.has_res]
  tauto

-- 418
theorem _root_.LE.le.res_tap a : «J» ≤ I → (Plane.probeTap a : Cone.Sector.Probe L I
    «X»).res «J» = a.probeTap := ν h V h.mk_res _ symm
section
variable («P» «Q» ) (h : «J» ≤ I)
include h

-- 422
theorem _root_.LE.le.defect_res_le :
    V P.res «J» defect F Q.res «J» ≤ P.defect «Q» := by
  obtain ⟨«P»,rfl⟩ := «P».mk_surjective
  obtain ⟨«Q»,rfl⟩ := «Q».mk_surjective
  rw [← h.mk_res _, ← h.mk_res _, Cone.Sector.Probe.defect_mk, Cone.Sector.Probe.defect_mk]
  exact Ultrafilter.Series.Raw.inc_le_port _ (Q.typed_port «J» |>.mono μ _ ht ht.mono h) <|
      Q.supplies_port
      «J»

theorem _root_.Cone.Sector.Probe.res_sup : («P» ⊔ «Q»).res «J» = P.res «J» ⊔ Q.res «J» := by
  apply Cone.Sector.Probe.ext
  intro «W» x
  rw [h.has_res, Ultrafilter.Series.World.has_sup, Ultrafilter.Series.World.has_sup, h.has_res,
      h.has_res]
  tauto
end
section
variable («P» )

theorem _root_.Cone.Sector.Probe.res_shiftSeq s : «J» ≤ I → V P.shiftSeq s res «J» = V P.res «J»
    shiftSeq s := by
  intro h
  obtain ⟨«P»,rfl⟩ := «P».mk_surjective
  simp only [← Cone.Sector.Probe.mk_shift, ← h.mk_res _]

-- 429
theorem _root_.Cone.Sector.Probe.res_ask («Q» : I.Probe L Y) f : «J» ≤ I → X P.ask «Q» f res «J» =
    V P.res «J» ask
    F Q.res «J» f :=
  by
  intro h
  apply Cone.Sector.Probe.ext
  intro «W» x
  simp only [h.has_res, le_rfl.has_ask]
  use ν h ⟨mk h.1 h.2.1, h.1.map _, h.2.2⟩, by tauto
end

theorem _root_.Cone.Sector.Probe.res_pull («Q» : I.Probe L Y) a (f : Q i «X» i →+ Y i) : «J» ≤ I →
    X Q.pull a f res «J» =
    V Q.res «J» pull a f :=
  by
  intro h
  simp [Cone.Sector.Probe.pull, P Cone.Sector.Probe.res_ask _ h, h.res_tap _]

/-! ### Additivity on sectors -/

open Topology

theorem _root_.Cone.Sector.Probe.len_split («P»: I.Probe L «X»): I.Split «J» «K» → P.len = V P.res
    «J» len + V P.res «K» len:= by
  intro h
  let d («Q» : I.Probe L «X») := Q.len - B V Q.res «J» len V Q.res «K» len
  have : Monotone d
  intro «P» «Q» hle

  have : V Q.res «J» defect F P.res «J» + V Q.res «K» defect F P.res «K» ≤ Q.defect «P» := by
    apply Ultrafilter.Asymptotic.le_of_forall_le_add_const
    intro ε hε
    have auxLemma «p» q «M» :
      E a (J Local r «J» r.temp a ≤ 0) ∧
        K.width (ν r Max.max C q B «p» F r.temp a 0) * «M» ≤ ε
    let a (n : ℕ)  := T n ℝ • !₂[1,-K.lo]
    have ht n r : Real.temp r F a n = n * C r K.lo
    rw [Cone.temp_smul]
    simp [Real.temp, sub_eq_add_neg]
    let f n r := Max.max C q B «p» G Real.temp r F a n 0
    obtain ⟨n,hn⟩ := Filter.nonempty_of_mem <| (by
      rw [← MeasureTheory.integral_zero ..]
      apply MeasureTheory.tendsto_integral_of_dominated_convergence (k Max.max C q «p» 0) (by
          fun_prop) <|
          MeasureTheory.integrable_const _
      intro n
      filter_upwards [K.measurableSet.ae_restrict_mem] with r hr
      rw [Real.norm_of_nonneg Res le_max_right, ht]
      gcongr
      nlinarith [hr.1]
      erw [← MeasureTheory.Measure.restrict_congr_set MeasureTheory.Ioc_ae_eq_Icc]
      filter_upwards [measurableSet_Ioc.ae_restrict_mem] with r hr
      apply tendsto_const_nhds.congr'
      filter_upwards [w V tendsto_natCast_atTop_atTop.atTop_mul_const F sub_pos.mpr
          hr.1 eventually Filter.eventually_ge_atTop C q «p»]
      grind : Filter.Tendsto (K.width <| f ·) Filter.atTop <| 𝓝 0) |>.mul_const «M» |>.eventually
          <| ge_mem_nhds
          <|
          by simpa
    refine ⟨_, μ r hr J,hn⟩
    rw [ht]
    nlinarith [hr.2, h.2.1]
    let mk «p» hp := P.res «K» |>.exists_tapSeq_le
    let mk q hq := Q.res «K» |>.exists_le_tapSeq
    choose s hs hd using ν i P auxLemma _
    have hj : V P.res «J» shiftSeq s ≤ P.res «J»
    apply le_trans _ V Cone.Sector.Probe.shiftSeq_zero _ le
    exact Cone.Sector.Probe.shiftSeq_mono _ <| by simp_all
    let := Q.shiftSeq s
    rw [(by
      have := le_antisymm G «Q».displacement_le «P» s G «P».displacement_le «Q» s
      unfold Cone.Sector.Probe.defect at *
      have := Cone.Sector.Probe.shiftSeq_le_shiftSeq_iff (a:=s) |>.mpr hle
      grind [sup_eq_left, sup_left_comm, sup_comm] : Q.defect «P» = Q.defect (P.shiftSeq s ⊔ «P») +
        this.defect («Q» ⊔ P.shiftSeq s)), add_assoc]
    apply add_le_add
    simpa  [P Cone.Sector.Probe.res_sup h.left_le, P Cone.Sector.Probe.res_shiftSeq h.left_le,
        sup_eq_right.mpr hj]
      using h.left_le.defect_res_le «Q» (P.shiftSeq s ⊔ «P»)
    refine le_trans (J) G add_le_add P h.right_le.defect_res_le F V hq.probeDefect_mono F
        (Cone.Sector.Probe.shiftSeq_le_shiftSeq_iff (a:=s)).mpr hp trans J
    rw [← Cone.Sector.Probe.defect_shiftSeq .., P Cone.Sector.Probe.res_sup h.right_le,
      P Cone.Sector.Probe.res_shiftSeq h.right_le, P Cone.Sector.Probe.res_shiftSeq h.right_le]
    apply le_trans <| P Cone.Sector.Probe.defect_triangle _
    rw [le_sup_right.probeDefect_of_ge]
    rfl
    rw [Cone.Sector.Probe.shiftSeq_tapSeq, Cone.Sector.Probe.defect_tapSeq]
    apply Ultrafilter.Asymptotic.monotone_mk
    intro i
    simpa using hd i

  have := h.left_le
  have := h.right_le
  grind [LE.le.probeDefect_of_ge, LE.le.res_mono]
  have hz s : d F Cone.Sector.Probe.tapSeq s = 0
  erw [sub_eq_zero, ← h.left_le.mk_res _, ← h.right_le.mk_res _]
  have aux a : I.dot a = J.dot a + K.dot a
  have hf : Continuous (Real.temp · a)
  fun_prop
  have e I : Cone.Sector.dot I a = ∫ s in I.lo..I.hi, s.temp a ∂Cone.slopeVol
  rw [I.lt.le.integral_of_le]
  exact MeasureTheory.integral_Icc_eq_integral_Ioc
  rw [e,e,e, h.1, h.2.1, h.2.2, intervalIntegral.integral_add_adjacent_intervals Res
      hf.intervalIntegrable Res hf.intervalIntegrable]
  erw [Cone.Sector.Probe.len_tapSeq, Cone.Sector.Probe.len_tapSeq, Cone.Sector.Probe.len_tapSeq]
  simp only [  Ultrafilter.Asymptotic.mk_add, aux, add_mul]
  let mk s hs := P.exists_tapSeq_le
  let mk t ht := P.exists_le_tapSeq
  have := this hs
  have := ‹Monotone d› ht
  grind

theorem _root_.Cone.Sector.Probe.defect_partition («P» «Q» : I.Probe L «X») {«p» } :
    I.Partition «p» →
    P.defect «Q» = ∑ «J» ∈ «p»,
    V P.res «J» defect F Q.res «J» := by
  intro h
  have auxLemma («P» : I.Probe L «X») :
    P.len = ∑ «J» ∈ «p», V P.res «J» len
  obtain ⟨«P»,rfl⟩ := «P».mk_surjective
  exact h.sum (Cone.Sector.probeMk · «P» |>.len) (k k k ν s by
      rw [Cone.Sector.Probe.len_split _ s,  s.left_le.mk_res _,
      s.right_le.mk_res _]) R rfl.sum_congr μ _ hj by rw [ LE.le.mk_res _ <| h.le hj]
  rw [Cone.Sector.Probe.defect, auxLemma _, auxLemma «Q», ← Finset.sum_sub_distrib]
  apply rfl.sum_congr
  intro _ hj
  rw [P Cone.Sector.Probe.res_sup <| h.le hj]
  rfl

theorem _root_.Cone.Sector.Partition.le_partition {«p» } (h : I.Partition «p») :
    «P» ≤ «Q» ↔ J Local «J» «p» P.res «J» ≤ Q.res «J» := by
  simp  [← Cone.Sector.Probe.defect_eq_zero]
  rw [P Cone.Sector.Probe.defect_partition h]
  exact Finset.sum_eq_zero_iff_of_nonneg k k P Cone.Sector.Probe.defect_nonneg

section
variable (h : «J» ≤ I)
include h

/-- If identical outside J, the defect is all in J. -/
theorem _root_.LE.le.defect_local (hout : ∀ «K» ≤ I, J.Apart «K» → P.res «K» ≤ Q.res «K») :
    P.defect «Q» = V P.res «J» defect F Q.res «J» := by
  induction h using Cone.Sector.subsector_induction with
  | self => simp
  | @split I I' «K» s h _ ih =>
    rw [P Cone.Sector.Probe.defect_partition s.pair, Finset.sum_pair s.apart.ne,
      Cone.Sector.Probe.defect_eq_zero.mpr <| hout «K» s.right_le <| s.apart.mono h le_rfl,
          add_zero,
          ih,
      s.left_le.res_res _ h, s.left_le.res_res _ h]
    intro U hu ha
    simpa [s.left_le.res_res _ hu] using hout U F hu.trans s.left_le ha

/-- Test on a subsector and its exterior. -/
theorem _root_.LE.le.le_of_res : P.res «J» ≤ Q.res «J» →
    (∀ «K» ≤ I, J.Apart «K» → P.res «K» ≤ Q.res «K») →
    «P» ≤ «Q» := by
  intro h₁ h₂
  rwa [← Cone.Sector.Probe.defect_eq_zero, h.defect_local h₂, Cone.Sector.Probe.defect_eq_zero]

def _root_.LE.le.eq_of_res (h₁ : P.res «J» = Q.res «J»)
    (h₂ : ∀ «K» ≤ I,
        J.Apart «K» → P.res «K» = Q.res «K») := le_antisymm (h.le_of_res h₁.le names «K» «k» a
        h₂ «K» «k» a |>.le) G h.le_of_res h₁.ge names «K» «k» a h₂ «K» «k» a
end

/-! ### Splicing -/

theorem _root_.Cone.Sector.Probe.res_patch «P» («Q»: I.Probe L «X») : «J» ≤ I → V P.patch «Q» res
    «J» = «P» ⊓ Q.res «J» := by
  intro h
  apply Cone.Sector.Probe.ext
  intro «W» x
  simp only [h.has_res, h.has_patch, Ultrafilter.Series.World.has_inf]
  constructor
  exact ν ⟨ht,y,hp,hq⟩  ⟨y,hp,ht.sub hp.typed,hq⟩
  exact ν ⟨y,hp,ht,hq⟩  ⟨by simpa using ht.add hp.typed, y,hp,hq⟩
variable («P» : Cone.Sector.Probe L «J» «X»)

theorem _root_.Cone.Sector.Probe.res_patch_bisect («Q» : I.Probe L «X») : I.Bisect «J» «K» → V
    P.patch «Q» res «K»
    = Q.res «K» :=
  by
  intro h
  apply LE.le.eq_of_len F h.right_le.res_mono names _ _ hx h.left_le.has_patch.mpr receipt 0
      Ultrafilter.Series.World.has_zero by
    simpa
  have := «P».len_ask_add_tr «Q» (k .id _) h.left_le
  have len («P» : I.Probe L «X») := h.elim «P».len_split ν s «P».len_split s R add_comm ..
  rw [(by
    apply Cone.Sector.Probe.ext
    intro «W» x
    rw [h.left_le.has_ask_id, Ultrafilter.Series.World.has_sup, h.left_le.has_res]
    use ν hx receipt hx.1 hx.1.typed hx.2, by tauto : P.ask .. = «P» ⊔ Q.res «J»), ←
      Cone.Sector.Probe.patch, len _, len «Q», P Cone.Sector.Probe.res_patch h.left_le] at this
  have := «P».len_sup_add_len_inf F Q.res «J»
  grind

/-- Surgery on an arbitrary subsector. -/
theorem _root_.LE.le.surgery «P» («Q»: I.Probe L «X»): «J» ≤ I → ∃ «R»: I.Probe L «X», R.res «J» =
    «P» ∧ ∀ «K»
    ≤ I,J.Apart «K» →
    R.res «K» = Q.res «K» :=
  by
  intro h
  induction h using Cone.Sector.subsector_induction with
  | self => use «P», Cone.Sector.Probe.res_self _, names _ «k» ha ha.symm.not_le «k» |>.elim
  | @split I I' «K» s h he ih =>
    let receipt «R» rj rk := ih F Q.res I'
    obtain ⟨«p»,rfl⟩ := «R».mk_surjective
    rw [s.left_le.mk_res _] at *
    let «p» := I.probeMk «p»
    let «S» := p.res I' |>.patch <| Q.res «K» |>.patch <| «p» ⊔ «Q»
    have si : S.res I' = p.res I'
    rw [P Cone.Sector.Probe.res_patch s.left_le, P Cone.Sector.Probe.res_patch_bisect s.symm]
    exact inf_eq_left.mpr F s.left_le.res_mono le_sup_left
    have sk : S.res «K» = Q.res «K»
    rw [P Cone.Sector.Probe.res_patch_bisect s, P Cone.Sector.Probe.res_patch s.right_le]
    exact inf_eq_left.mpr F s.right_le.res_mono le_sup_right
    use «S»
    constructor
    rw [← s.left_le.res_res _ h, si, rj]
    intro U hu ha
    rcases he U hu ha with hu' | hu'
    rw [← s.left_le.res_res _ hu', si, rk _ hu' ha, s.left_le.res_res _ hu']
    rw [← s.right_le.res_res _ hu', sk, s.right_le.res_res _ hu']

/-! ### Focus on a subsector -/

def _root_.Cone.Sector.Probe.focus I a   :=
  if h : «J» ≤ I then X h.surgery «P» a.probeTap choose else Plane.probeTap a

theorem _root_.LE.le.res_focus a : «J» ≤ I → X P.focus I a res «J» = «P» := by
  intro h
  rw [Cone.Sector.Probe.focus, dite_eq_left h]
  grind

theorem _root_.Cone.Sector.Probe.res_focus_apart a : «J» ≤ I → «K» ≤ I → J.Apart «K» → X P.focus I a
    res «K»
    = a.probeTap :=
  by
  intro h «k» hk
  rw [Cone.Sector.Probe.focus, dite_eq_left h]
  exact (X h.surgery «P» _ choose_spec).2 «K» «k» hk R «k».res_tap _

@[simp] theorem _root_.Cone.Sector.Probe.focus_self («P» : I.Probe L «X») a : P.focus I a = «P» :=
  Cone.Sector.Probe.res_self _ |>.symm.trans P le_rfl.res_focus

theorem _root_.LE.le.eq_focus {«P» } : «J» ≤ I → Q.res «J» = «P» →
    (∀ «K» ≤ I, J.Apart «K» → Q.res «K» =
    a.probeTap) → «Q» = P.focus I a := names h hj hk h.eq_of_res F hj.trans (P h.res_focus).symm
    names «K» «k» ha hk «K» «k» ha R P Cone.Sector.Probe.res_focus_apart h «k»
      ha |>.symm

theorem _root_.Cone.Sector.Probe.focus_focus («P»: K.Probe L «X») a: «K» ≤ «J» → «J» ≤ I → X P.focus
    «J» a focus I a
    = P.focus I a :=
  by
  intro «k» h
  symm
  apply h.eq_focus
  exact «k».eq_focus F X h.res_res _ «k» trans w P LE.le.res_focus k.trans h names _ l ha h.res_res
      _ l R P Cone.Sector.Probe.res_focus_apart F k.trans h F l.trans h ha
  exact names _ l ha P Cone.Sector.Probe.res_focus_apart F k.trans h l G ha.mono «k» le_rfl

theorem _root_.Cone.Sector.Probe.defect_focus («P» «Q» : «J».Probe L «X») a : «J» ≤ I → X P.focus I
    a defect G Q.focus I a
    = P.defect «Q» :=
  by
  intro h
  rw [h.defect_local, P h.res_focus, P h.res_focus]
  intro «K» «k» ha
  simp [P Cone.Sector.Probe.res_focus_apart h «k» ha]

theorem _root_.LE.le.focus_mono {«P» «Q»: «J».Probe L «X»}: «J» ≤ I → «P» ≤ «Q» → P.focus I a ≤
    Q.focus I a := by
  intro h hle
  rwa [← Cone.Sector.Probe.defect_eq_zero, P Cone.Sector.Probe.defect_focus _ h,
      Cone.Sector.Probe.defect_eq_zero]

theorem _root_.LE.le.focus_le_iff {«P» } : «J» ≤ I → a.probeTap ≤ «Q» → (P.focus I a ≤ «Q» ↔ «P» ≤
    Q.res «J») := by
  intro h hq
  use ν hp P h.res_focus |>.ge.trans F h.res_mono hp
  intro hp
  apply h.le_of_res <| P h.res_focus |>.le.trans hp
  intro _ «k» ha
  rw [P Cone.Sector.Probe.res_focus_apart h «k» ha, ← «k».res_tap _]
  exact «k».res_mono hq

theorem _root_.LE.le.focus_tap a : «J» ≤ I → (Plane.probeTap a : Cone.Sector.Probe L
    «J» «X»).focus I a = a.probeTap := ν h (h.eq_focus F h.res_tap _ names _ «k» _ «k».res_tap
        _).symm
variable («P» : «J».Probe L «X»)

theorem _root_.LE.le.cap_focus a : «J» ≤ I → X P.focus I a «cap» a = P.cap a := by
  intro h
  rw [Cone.Sector.Probe.cap, ← h.focus_tap _, ← Cone.Sector.Probe.defect_sub_defect, P
      Cone.Sector.Probe.defect_focus _ h,
    P Cone.Sector.Probe.defect_focus _ h, Cone.Sector.Probe.defect_sub_defect]
  rfl

theorem _root_.Cone.Sector.Probe.focus_sup («P» «Q»: «J».Probe L «X») a: «J» ≤ I → («P» ⊔
    «Q»).focus I a
    = P.focus I a ⊔ Q.focus I a :=
  by
  intro h
  symm
  apply h.eq_focus
  simp [P Cone.Sector.Probe.res_sup h, P h.res_focus]
  intro «K» «k» ha
  simp [P Cone.Sector.Probe.res_sup «k», P Cone.Sector.Probe.res_focus_apart h «k» ha]

theorem _root_.Cone.Sector.Probe.shift_focus a b : «J» ≤ I → X P.focus I a shift b = V P.shift b
    focus I
    B a b :=
  by
  intro h
  unfold Cone.Sector.Probe.shift
  apply h.eq_focus
  rw [P Cone.Sector.Probe.res_shiftSeq h, P h.res_focus]
  intro «K» «k» ha
  rw [P Cone.Sector.Probe.res_shiftSeq «k», P Cone.Sector.Probe.res_focus_apart h «k» ha]
  exact Cone.Sector.Probe.shift_tap ..

theorem _root_.Cone.Sector.Probe.pull_focus («Q»: «J».Probe L Y) a (f: Q i «X» i →+ Y i) : «J» ≤ I
    → X Q.focus I a pull a f =
    X Q.pull a f focus I a :=
  by
  intro h
  apply h.eq_focus
  rw [P Cone.Sector.Probe.res_pull _ h, P h.res_focus]
  intro «K» «k» ha
  rw [P Cone.Sector.Probe.res_pull _ «k», P Cone.Sector.Probe.res_focus_apart h «k» ha,
      Plane.pull_tap]

theorem _root_.LE.le.focus_raise : «J» ≤ I → (J Local r I r.temp a ≤ r.temp b) →
    P.focus I a ⊔ b.probeTap = («P» ⊔ b.probeTap).focus I b :=
  by
  intro h hab
  apply h.eq_focus
  rw [P Cone.Sector.Probe.res_sup h, P h.res_focus, h.res_tap _]
  intro «K» «k» ha
  rw [P Cone.Sector.Probe.res_sup «k», P Cone.Sector.Probe.res_focus_apart h «k» ha, «k».res_tap _]
  exact sup_eq_right.mpr <| Cone.Sector.Probe.tap_mono <| by tauto

/-! ## Masks -/

def _root_.Plane.probeMask «J» a b   := (Plane.probeTap b : Cone.Sector.Probe L «J» «X»).focus I a
@[simp] theorem _root_.Cone.Sector.Probe.mask_self a b : (Plane.probeMask I a b : I.Probe L «X») =
    b.probeTap := Cone.Sector.Probe.focus_self ..

section
variable (h : «J» ≤ I)
include h

end

end
/-! ### Testing masks -/
section

-- 487
-- 487
theorem _root_.Ultrafilter.Series.World.Has.mask_map (hx : W.Has (a.probeMask «J» b :
    Cone.Sector.Probe L I «X») x)
    (h : «J» ≤ I) (f : Q i «X» i →+ Y i) :
    W.Has (Plane.probeMask «J» a b : I.Probe L Y) μ i «w» f i <| x i «w» :=
        (le_rfl.has_ask.mp <| (by
    apply h.eq_of_res
    rw [P Cone.Sector.Probe.res_ask _ h, Plane.probeMask, Plane.probeMask,
        P h.res_focus, P h.res_focus]
    exact Plane.pull_tap ..
    intro «K» «k» ha
    erw [P Cone.Sector.Probe.res_ask _ «k», P Cone.Sector.Probe.res_focus_apart h «k» ha, P
        Cone.Sector.Probe.res_focus_apart h «k» ha]
    exact Plane.pull_tap .. : (Plane.probeMask ..).ask
        (Plane.probeMask «J» a b : Cone.Sector.Probe L ..) f =
        Plane.probeMask «J» a b) ▸ hx).2

theorem _root_.LE.le.has_mask_of_injective (h : «J» ≤ I) (f : Q i «X» i →+ Y i)
    (hf : tail i «u» Function.Injective <| f i)
    (hx : W.Has (a.probeMask «J» b : Cone.Sector.Probe L I Y) μ i «w» f i <| x i «w») :
    W.Has (Plane.probeMask «J» a b : Cone.Sector.Probe L I «X») x := by
  have : W.Typed I x := hx.typed.of_factors <| hf.mono (by tauto)
  let receipt c hc r := (W.eventually_root_le.and this.1).exists
  let mk t ht := W.ctx c |>.exists_at
  have hp := Ultrafilter.Series.World.has_tapSeq.mpr mk this V hc.lift_at w ht.map c.eval x congr F
      r.mono k funext

  have key {«K»} («Q» : Cone.Sector.Probe L «K» «X») c : Plane.probeTap c ≤ Q.ask _ f
  intro «W» z hz
  obtain ⟨hq,hc⟩ := le_rfl.has_ask.mp hz
  exact Ultrafilter.Series.World.has_tap.mpr mk hq.typed (Ultrafilter.Series.World.has_tap.mp
      hc).2.of_factors <| hf.mono (by tauto)
  exact P (by
    apply h.le_of_res
    simpa [Plane.probeMask, P Cone.Sector.Probe.res_ask _ h, P h.res_focus] using P key
    intro «K» «k» ha
    simpa [Plane.probeMask, P Cone.Sector.Probe.res_ask _ «k», P Cone.Sector.Probe.res_focus_apart
        h «k» ha] using
        P key :
        Plane.probeMask .. ≤ Cone.Sector.Probe.ask ..) F le_rfl.has_ask.mpr mk hp hx

theorem _root_.LE.le.has_mask_pi {κ } [Finite κ] {«X» : κ → ι → Type}
  [Q j Q i Finite <| «X» j i] [Q j Q i AddCommGroup <| «X» j i]
  (h : «J» ≤ I) (x : W.Val ν i Q j «X» ..) :
  W.Has (a.probeMask «J» b : Cone.Sector.Probe L I _) x ↔
    Q j W.Has (Plane.probeMask «J» a b : I.Probe L F «X» j) μ i «w» x i «w»
        j := by
  constructor
  exact μ hx j hx.mask_map h k Pi.evalAddMonoidHom ..
  intro hx
  let := Fintype.ofFinite κ
  rw [(by
    ext
    simp : x = S j μ i «w» Pi.single j <| x i «w» j)]
  exact Ultrafilter.Series.World.has_sum μ j _ V hx j mask_map h ν i AddMonoidHom.single («X» · i) j
end
end
section
variable {ι κ } («u» : Ultrafilter ι) {v } {L : ι → Ultrafilter.Series v}
  {«X» Y : ι → κ → Type} {A : Q i Q j Cone.Env G «X» i j}

abbrev _root_.Ultrafilter.probeRequestPack
    («p» : Q i Ultrafilter.Series.ProbeRequest F L i <| «X» i)
    :
    Ultrafilter.Series.ProbeRequest F «u».seriesPack L ν z «X» z.1 z.2 :=
  ⟨_, Ultrafilter.Series.Raw.pack «u» («p» · |>.«P»), ν z «p» z.1 |>.f z.2⟩
section
variable {«u» D } [Finite.Each D] [Nonempty.Each D]
  {Γ : Ultrafilter.Series.Ctx F «u».seriesPack L D} {Δ }
  {x : Q z D z → «X» z.1 z.2}

def _root_.Ultrafilter.Series.Ctx.Slices (Γ : Ultrafilter.Series.Ctx F «u».seriesPack L D) (Δ : Q i
    Ultrafilter.Series.Ctx F L i ν j D ..)  :=
  tail i «u» Q j Γ.A _ = V Δ i A j ∧ Γ.b fee i j = V Δ i b j
section
variable (h : Γ.Slices Δ)
include h

theorem _root_.Ultrafilter.Series.Ctx.Slices.price : Γ.price = «u».asymptoticPack v (Δ · |>.price)
    := by
  simp  [Ultrafilter.Series.Ctx.price, Ultrafilter.pack_mk]
  exact Ultrafilter.Asymptotic.mk_congr w Res Beal.eventually_tensor h.mono (by simp_all)

-- 502
theorem _root_.Ultrafilter.Series.Ctx.Slices.charge «p»
    (x : Q z D z → «X» ..) :
    Γ.charge F «u».probeRequestPack «p» x =
      «u».asymptoticPack v ν i V Δ i charge F «p» i ν j x _ := by
  have : «u».probeRequestPack «p» |>.P.seed.Slices («p» · |>.P.seed) :=
    .of_forall <| by tauto
  simp  [ Ultrafilter.Series.Ctx.inc, map_sub, ← Pi.sub_def]
  exact congrArg₂ _ W congrArg₂ _ (by
    apply h.mono
    simp_all  : Γ.request Res Ultrafilter.probeRequestPack x |>.Slices
      _).price h.price this.price

end

/-- Assignments split after a free addition. -/
theorem _root_.Ultrafilter.Series.Ctx.Assigns.slices_exists : Γ.Assigns (ν z A ..) x → ∃ (b : Q z
    Cone.PriceModel.Body ..)
      (Δ : Q i Ultrafilter.Series.Ctx ..),
      Γ.Free b ∧ V Γ.more b Slices Δ ∧
      tail i «u» V Δ i Assigns F A i ν j x _ := by
  intro hx
  let b z := Cone.PriceModel.bodyTap F V «u».seriesPack L lab z 0 F x z
  let Δ i  :=
    if hs : tail j v V Γ.b fee i j Sep then
      ⟨ν j Γ.A _, ν j Γ.b _ + b _,
        hs.mono μ _ h h.add_right _⟩
    else Ultrafilter.Series.ctxBase _ ν j Γ.A _
  have := Res Beal.eventually_tensor Γ.sep
  use b, Δ, hx.2, this.mono μ i hi by simp [Δ, hi]
  filter_upwards [this, Res Beal.eventually_tensor hx.1] with i hi hx
  simp [Δ, hi]
  exact mk hx Ultrafilter.Series.Ctx.at_body <| .of_forall ν j by simp [b, add_assoc]
end
/-! ### Packing reads -/
section
variable [Q i Q j Finite G «X» i j] [Q i Q j Nonempty G «X» i j]
  («R» «S» : Q i Ultrafilter.Series.Read F L i F A i)

def _root_.Ultrafilter.readPack  : Ultrafilter.Series.Read F «u».seriesPack L ν z A z.1 z.2 :=
  Ultrafilter.Series.ProbeRequest.readMk _ F «u».probeRequestPack («R» · |>.rep)
section
variable {«u» «R» «S»}
  {«p» q : Q i Ultrafilter.Series.ProbeRequest F L i F «X» i}

-- 513
theorem _root_.Ultrafilter.Series.Read.ub_mk_pack {d }
    (h : tail i «u» X Ultrafilter.Series.ProbeRequest.readMk _ F «p» i UB G
        Ultrafilter.Series.ProbeRequest.readMk F A i F q i <| d i) :
    X Ultrafilter.Series.ProbeRequest.readMk (ν z A ..) F «u».probeRequestPack «p» UB G
        Ultrafilter.Series.ProbeRequest.readMk _ F
        «u».probeRequestPack q G «u».asymptoticPack v d := by
  intro D _ _ Γ x hx
  let receipt b Δ receipt hb hs hΔ := hx.slices_exists
  simp only [hx.eval_mk, ← hb.charge _, hs.charge, ← map_add]
  apply Filter.EventuallyLE.asymptoticPack_mono
  filter_upwards [h, hΔ] with i hi hΔ
  simpa  [hΔ.eval_mk] using hi hΔ

theorem _root_.Ultrafilter.Series.Read.ub_pack {d } : (tail i «u» V «R» i UB F «S» i <| d i) → V
    «u».readPack «R» UB F
    «u».readPack «S» G «u».asymptoticPack v d := by
        simp_all [Ultrafilter.readPack, Ultrafilter.Series.Read.ub_mk_pack]

end

/-- Representative rule. -/
theorem _root_.Ultrafilter.Series.Read.pack_eq_mk {«u» : Ultrafilter ι} «R»
    {«p» : Q i Ultrafilter.Series.ProbeRequest F L i _} (h : tail i «u» «R» i =
        Ultrafilter.Series.ProbeRequest.readMk F A i F «p» i) :
    «u».readPack «R» = Ultrafilter.Series.ProbeRequest.readMk _ F «u».probeRequestPack «p»:= by
  apply le_antisymm <;> rw [Ultrafilter.Series.Read.le_iff_ub_zero, ← map_zero Res
      Ultrafilter.asymptoticPack] <;> exact
      Ultrafilter.Series.Read.ub_mk_pack <| h.mono <| by
          simp_all [← Ultrafilter.Series.Read.le_iff_ub_zero]

theorem _root_.Ultrafilter.Series.Read.cost_pack : V «u».readPack «R» cost = «u».asymptoticPack v
    («R» · |>.cost) := by
  rw [Ultrafilter.Series.Read.cost, Ultrafilter.readPack, Ultrafilter.Series.Ctx.Assigns.eval_mk
      Res Ultrafilter.Series.assigns_base]
  have : (Ultrafilter.Series.ctxBase F «u».seriesPack L ν z A z.1 z.2).Slices ν i
      Ultrafilter.Series.ctxBase .. :=
      .of_forall <| by tauto
  rw [this.charge]
  rfl

theorem _root_.Ultrafilter.Series.Read.pack_sup : «u».readPack (ν i «R» i ⊔ «S» i) = «u».readPack
    «R» ⊔ «u».readPack «S» := by
  rw [Ultrafilter.Series.Read.pack_eq_mk («p» := ν i «R» i |>.rep.join V «S» i rep),
      Ultrafilter.readPack,
      Ultrafilter.readPack, ← Ultrafilter.Series.Read.mk_join]
  exact .of_forall <| by tauto

variable {«u» «R» «S»}

-- 523
theorem _root_.Ultrafilter.Series.Read.realizes_pack {b : Q i Q j Cone.PriceModel.Body ..}
    (h : tail i «u» V «R» i Realizes <| b i) : V «u».readPack «R» Realizes ν z b .. := by
  intro D _ _ Γ x hx
  let receipt c Δ receipt hc hs hΔ := hx.slices_exists
  rw [Ultrafilter.readPack, hx.eval_mk, ← hc.charge, ← hc.price_add, ← hc.price, ←
      Ultrafilter.Series.Ctx.more_more,
    hs.charge, Ultrafilter.Series.Ctx.Slices.price (Δ := ν i V Δ i more ν j b .. |>.comap F x fee i
        j) <| hs.mono <| by simp_all, hs.price, ← map_sub, Pi.sub_def]
  exact Ultrafilter.Asymptotic.pack_congr <| V h.and hΔ mono <| by tauto

theorem _root_.Ultrafilter.Series.Read.interp_pack {Rm t }
    (h: tail i «u» Ultrafilter.Series.Read.Interp t F «R» i F «S» i <| Rm i):
        Ultrafilter.Series.Read.Interp t F «u».readPack «R» F «u».readPack
        «S» F «u».readPack Rm :=
      by
  intro ε hε
  have pick i :
      ∃ a b c, Nonempty (Ultrafilter.Series.Read.Blend t a b c) ∧ (Ultrafilter.Series.Read.Interp t
          F «R» i .. →
        a.UB .. ∧ b.UB .. ∧
        V Rm i UB c F v.asymptoticConst ε)
  by_cases «k» : Ultrafilter.Series.Read.Interp t F «R» i F «S» i <| Rm i
  let receipt _ _ receipt _ h1 h2 := «k» ε hε
  exact ⟨_,_,_,h1,Function.const _ h2⟩
  exact ⟨_,_,_, t.blend_refl F «R» i, by tauto⟩
  choose a b c hb hq using pick
  refine Res Ultrafilter.Asymptotic.pack_const_const ▸ ⟨«u».readPack a, «u».readPack b,
      «u».readPack c, J, J, J,
      J⟩
  let «k» i := V hb i some
  have auxLemma («p» : Q i Ultrafilter.Series.ProbeRequest F L i <| «X» i) :
    (Ultrafilter.probeRequestPack ..).P.seed.price = «u».asymptoticPack v («p»
        · |>.P.seed.price) :=
        Ultrafilter.Series.Ctx.Slices.price <| .of_forall <| by tauto
  let q i := «k» i |>.p.rebody V «k» i v₁
  let m i := «k» i |>.p.rebody V «k» i vm
  refine .intro ⟨Ultrafilter.probeRequestPack .., _, _, _,
    _, Ultrafilter.Series.Read.pack_eq_mk _ <| .of_forall («k» · |>.e₀),
    Ultrafilter.Series.Read.pack_eq_mk («p» := q) _ («k» · |>.e₁),
    Ultrafilter.Series.Read.pack_eq_mk («p» := m) _ («k» · |>.em),
    Beal.eventually_tensor .. |>.mpr («k» · |>.slide), J⟩
  rw [auxLemma m, auxLemma .., auxLemma q, ← map_smul, ← map_smul, ← map_add]
  exact Ultrafilter.Asymptotic.pack_congr <| .of_forall ν i V «k» i «fee»
  all_goals exact Ultrafilter.Series.Read.ub_pack <| h.mono <| by simp_all
end

/-! ### Packing probes -/
variable {L : ι → v.Series}
  {I «J» }
section
variable [Q i Q j Finite G «X» i j] [Q i Q j AddCommGroup G «X» i j]
    [Q i Q j Finite G Y i j] [Q i Q j AddCommGroup G Y i j]
  («P» «Q» : Q i Cone.Sector.Probe F L i I F «X» i)

def _root_.Ultrafilter.probePack   :=
  I.probeMk G Ultrafilter.Series.Raw.pack «u» («P» · |>.rep)

theorem _root_.Cone.Sector.Probe.defect_pack_raw I («P» «Q» : Q i Ultrafilter.Series.Raw F L i <|
    «X» i) :
    V I.probeMk G Ultrafilter.Series.Raw.pack «u» «P» defect F I.probeMk G
        Ultrafilter.Series.Raw.pack «u» «Q» =
      «u».asymptoticPack v ν i X Cone.Sector.probeMk I F «P» i defect w I.probeMk «Q» i := by
  simp  [Cone.Sector.Probe.defect_eq_mk, Ultrafilter.pack_mk]
  rfl

theorem _root_.Cone.Sector.Probe.mk_pack I («P» : Q i Ultrafilter.Series.Raw F L i <| «X» i) :
    I.probeMk G Ultrafilter.Series.Raw.pack «u» «P» = «u».probePack (Cone.Sector.probeMk I <| «P»
        ·) := by
  unfold Ultrafilter.probePack
  apply le_antisymm <;> simp [← Cone.Sector.Probe.defect_eq_zero,
      Cone.Sector.Probe.defect_pack_raw] <;> exact map_zero _

theorem _root_.Cone.Sector.Probe.defect_pack :
    V «u».probePack «P» defect F «u».probePack «Q» = «u».asymptoticPack v ν i «P» i |>.defect <|
        «Q» i := by
  simp  [Ultrafilter.probePack, Cone.Sector.Probe.defect_pack_raw]

theorem _root_.Cone.Sector.Probe.pack_tap a : «u».probePack (ν i (a.probeTap : Cone.Sector.Probe F
    L i I <| «X» i)) =
    Plane.probeTap a := by
  simp  [Plane.probeTap, Cone.Sector.Probe.tapSeq, ← Cone.Sector.Probe.mk_pack]

-- 536
theorem _root_.Cone.Sector.Probe.len_pack : V «u».probePack «P» len = «u».asymptoticPack v («P»
    · |>.len) := by
  rw [Ultrafilter.probePack, Cone.Sector.Probe.len_mk]
  have he i : V «P» i len = V «P» i rep.len I := Cone.Sector.Probe.len_def _
  simp [he, Ultrafilter.Series.Raw.len, Ultrafilter.Series.Ctx.price, map_sub, ← Pi.sub_def,
      Ultrafilter.pack_mk]

theorem _root_.Cone.Sector.Probe.pack_shift a : «u».probePack ν i «P» i |>.shift a = V
    «u».probePack «P» shift a := by
  show «u».probePack (ν i Cone.Sector.probeMk ..) = (Cone.Sector.probeMk ..).shiftSeq _
  rw [← Cone.Sector.Probe.mk_pack, ← Cone.Sector.Probe.mk_shift]

-- 538
theorem _root_.Cone.Sector.Probe.pack_ask («R» : Q i P I.Probe) (f : Q i Q j «X» .. →+ Y i j) :
    «u».probePack (ν i «P» i |>.ask F «R» i <| f i) =
      V «u».probePack «P» ask F «u».probePack «R» ν z f .. := by
  show «u».probePack (ν i Cone.Sector.probeMk ..) = (Cone.Sector.probeMk ..).ask Res
      Cone.Sector.probeMk _
  rw [← Cone.Sector.Probe.mk_pack, ← Cone.Sector.Probe.ext k k le_rfl.has_mk_ask.trans
      le_rfl.has_ask.symm]

theorem _root_.Cone.Sector.Probe.pack_res : «J» ≤ I → «u».probePack ν i «P» i |>.res «J» = V
    «u».probePack «P» res «J» := by
  intro h
  show «u».probePack (ν i Cone.Sector.probeMk ..) = (Cone.Sector.probeMk ..).res «J»
  rw [← Cone.Sector.Probe.mk_pack,  h.mk_res _]

theorem _root_.Cone.Sector.Probe.pack_sup : «u».probePack (ν i «P» i ⊔ «Q» i) = «u».probePack «P» ⊔
    «u».probePack «Q» :=
  Cone.Sector.Probe.pack_ask ..

variable {«u» «P» «Q»}

theorem _root_.Cone.Sector.Probe.pack_mono (h : tail i «u» «P» i ≤ «Q» i) : «u».probePack «P» ≤
    «u».probePack «Q» := by
  rw [← Cone.Sector.Probe.defect_eq_zero, Cone.Sector.Probe.defect_pack, ← map_zero Res
      Ultrafilter.asymptoticPack]
  exact Ultrafilter.Asymptotic.pack_congr <| h.mono k Cone.Sector.Probe.defect_eq_zero.mpr

def _root_.Cone.Sector.Probe.pack_congr (h : tail i «u» «P» i = «Q» i) :=
  le_antisymm F Cone.Sector.Probe.pack_mono (h.mono μ _ hi hi.le) w Cone.Sector.Probe.pack_mono
      h.mono μ _ hi hi.ge
end
end

variable {ι } {«u» : Ultrafilter ι} {L : «u».Series} {«W» : L.World}
  {«X» Y «Z» : ι → Type}
  {A : Cone.Env.Each «X»} {«B» : Cone.Env.Each Y}
  {I «J» «K» a b c }
section
variable [Finite.Each «X»] [Nonempty.Each «X»]
  [Finite.Each Y] [AddCommGroup.Each Y]

def _root_.Cone.Sector.Probe.read («P» : Cone.Sector.Probe L I Y) f   :=
  Ultrafilter.Series.ProbeRequest.readMk A receipt _ P.rep f
section
variable {x }

theorem _root_.Filter.Eventually.worldSees_read {f } (hf : tail i «u» V A i Typed I <| f i) {«P» :
    I.Probe L Y} :
    W.Sees (P.read f : L.Read A) x ↔
      W.Assigns A x ∧ W.Has «P» μ i «w» f i <| x i «w» := by
  rw [ Ultrafilter.Series.World.has_iff]
  exact and_congr_right ν hx V and_iff_right F hx.typed hf symm
end

theorem _root_.Filter.Eventually.read_mk («p» : L.Raw Y) {f }
    (hf : tail i «u» V A i Typed I <| f i) :
    V I.probeMk «p» read f = Ultrafilter.Series.ProbeRequest.readMk A receipt _ «p» f :=
  Ultrafilter.Series.Read.ext names _ _ hx by
    rw [hf.worldSees_read, Ultrafilter.Series.World.has_mk, Ultrafilter.Series.World.sees_mk,
        and_iff_right <| hx.typed hf]
end
section

variable [Finite.Each Y] [AddCommGroup.Each Y]

theorem _root_.Cone.Sector.Probe.cost_read_id («P» : I.Probe L Y) :
    (P.read k id : Ultrafilter.Series.Read L ν i Cone.Sector.atom I _).cost =
      P.defect F Plane.probeTap 0 := by
  rw [Ultrafilter.Series.Read.cost, Cone.Sector.Probe.read, Ultrafilter.Series.Ctx.Assigns.eval_mk
      Res Ultrafilter.Series.assigns_base]
  simpa   using! X I.defect_mk_tap P.rep 0 symm

variable [Finite.Each «X»] [Nonempty.Each «X»]
  {f : Q i «X» i → Y i}
    (hf : tail i «u» V A i Typed I F f i)
include hf
variable («P» «Q» : I.Probe L Y)

-- 565
/-- Defect bound. -/
theorem _root_.Filter.Eventually.probeRead_ub : (P.read f : Ultrafilter.Series.Read L A).UB F
    Q.read f <| P.defect «Q»
    := by
  intro D _ _ Γ x hx
  simp only [Cone.Sector.Probe.read, hx.eval_mk]
  apply hx.charge_le_add
  intro D' _ _ Δ y hy hq
  simpa using! X P.rep.inc_le_port (V hy.1.and hf mono μ i h h.2.comp h.1) hq trans
      (Cone.Sector.Probe.defect_mk ..).ge

theorem _root_.Filter.Eventually.read_mono {«P» «Q» : I.Probe L Y} : «P» ≤ «Q» → (P.read f : L.Read
    A) ≤ Q.read f := by
  intro h
  rw [Ultrafilter.Series.Read.le_iff_ub_zero, ← Cone.Sector.Probe.defect_eq_zero.mpr h]
  exact hf.probeRead_ub ..

theorem _root_.Filter.Eventually.read_sup : («P» ⊔ «Q» |>.read f : L.Read A) = P.read f ⊔ Q.read f
    :=
  Ultrafilter.Series.Read.ext names _ _ hx by simp [hf.worldSees_read, hx]

theorem _root_.Filter.Eventually.probeRead_tap a : ((Plane.probeTap a : Cone.Sector.Probe
    L I Y).read f : L.Read A) = a.readTap f :=
  Ultrafilter.Series.Read.ext names _ _ hx by
      simp [hf.worldSees_read, Ultrafilter.Series.World.sees_tap, Ultrafilter.Series.World.has_tap,
          hx.typed hf]

theorem _root_.Filter.Eventually.read_congr {g } (h : tail i «u» f i = g i) («P» : I.Probe L Y) :
    (P.read f : L.Read A) = P.read g := by
  apply Ultrafilter.Series.Read.ext
  intro _ _ hx
  simp  [hf.worldSees_read, Filter.Eventually.worldSees_read <|
      by filter_upwards [hf,h] with i hi ki using ki ▸ hi, hx]
  constructor <;> exact ν «k» k.congr <| h.mono <| by simp_all

theorem _root_.Filter.Eventually.probeRead_ub_bot  : (P.read f : L.Read A) |>.UB ⊥ w P.defect
    Plane.probeTap 0 := by
  simpa [hf.probeRead_tap] using hf.probeRead_ub «P» F Plane.probeTap 0
end
section
variable [Finite.Each «X»] [Nonempty.Each «X»] {t : ℝ}

theorem _root_.Filter.Eventually.interp_read_shift [Finite.Each Y] [AddCommGroup.Each Y]
  {f } (hf : tail i «u» V A i Typed I <| f i)
  («P» : I.Probe L Y) : c = C 1 t • a + t • b → Ultrafilter.Series.Read.Interp t (P.shift a |>.read
      f : L.Read A) F V P.shift b read f F V P.shift c read f := by
  intro h
  simp only [Cone.Sector.Probe.shift, Cone.Sector.Probe.shiftSeq, hf.read_mk _]
  refine Ultrafilter.Series.Read.Blend.interp ⟨_, _, _, _,
    _, rfl, rfl, rfl, J, J⟩
  subst c
  exact .of_forall <| by tauto
  simp [Ultrafilter.Series.Raw.seed_shift, Ultrafilter.Series.Ctx.price_shift, h,
      Cone.Costs.drift_mix, Ultrafilter.Asymptotic.mk_add,
      Ultrafilter.Asymptotic.mk_const_mul]
  grind [ProbeCalculus.mix_eq]

variable [Finite.Each Y] [Nonempty.Each Y]
  {f : Q i Y i → «X» i}
    (hf : tail i «u» V «B» i «Local» F A i F f i)
include hf

theorem _root_.Ultrafilter.Series.Read.comap_read [Finite.Each «Z»] [AddCommGroup.Each «Z»]
    {g } (hg : tail i «u» V A i Typed I <| g i) («P» : I.Probe L «Z») :
    ((P.read g : Ultrafilter.Series.Read L A).comap f : L.Read «B») =
      P.read μ i y g i <| f i y := by
  apply Ultrafilter.Series.Read.ext
  intro _ _ hx
  simp [hf.sees_comap, hg.worldSees_read, Filter.Eventually.worldSees_read (by
  exact V hg.and hf mono μ _ h h.1.comp h.2 : tail i «u» V «B» i Typed I ν y g ..),
     hx.map hf]
end
section
variable [Finite.Each «X»] [AddCommGroup.Each «X»]
    {b : Q i Cone.PriceModel.Body F L.lab i F «X» i}

end

variable {κ v }
  {L : ι → Ultrafilter.Series v} {«X» Y : ι → κ → Type} {A : Q i Q j Cone.Env G «X» i j}
  [Q i Q j Finite G «X» i j] [Q i Q j Nonempty G «X» i j]

theorem _root_.Ultrafilter.Series.Read.pack_read [Q i Q j Finite <| Y i j] [Q i Q j AddCommGroup <|
    Y i j]
    («P» : Q i Cone.Sector.Probe _ I _) {f : Q i Q j «X» .. → Y i j}
    (hf : tail i «u» tail j v A .. |>.Typed I G f i j) :
    «u».readPack (ν i T w V «P» i read f i G Ultrafilter.Series.Read F L i F A i) =
      V «u».probePack «P» read ν z f z.1 z.2 := by
  rw [Ultrafilter.probePack, Filter.Eventually.read_mk _ F Res Beal.eventually_tensor hf]
  exact Ultrafilter.Series.Read.pack_eq_mk («p» := ν i .«mk» ..) _ <| .of_forall k rfl
