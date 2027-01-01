-- Adapted from the FLTspeedrun source-token proof for Lean 4.38 and the Lines rules.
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
section
variable {ι u} {L : Ultrafilter.Series u} {W : L.World}
section
variable {X Y : TyOn ι} {I J a d} {x : W.Val X} {y : W.Val Y} [FiniteGroups X]
  [FiniteGroups Y]
structure _root_.Cone.Sector.Probe (L : u.Series) I (X : TyOn ι) [FiniteGroups X] where
  Cone.Sector.Probe.ofPred ::
  pred : ∀ W : L.World, W.Val X → Prop
  repr : ∃ p, pred = fun W x => W.Typed I x ∧ W.Supplies p x
def _root_.Ultrafilter.Series.World.Has W (P : Cone.Sector.Probe L I X) x :=
  P.pred W x
variable {P Q : Cone.Sector.Probe L I X} (P₁ : L.Raw X)
def _root_.Cone.Sector.probeMk I (P : L.Raw X) : Cone.Sector.Probe L I X :=
  ⟨_, P, rfl⟩
theorem _root_.Cone.Sector.Probe.ext (h : ∀ (W : L.World) x, W.Has P x ↔ W.Has Q x) :
    P = Q := by
  cases P
  congr
  funext
  exact propext h.infer2
instance : PartialOrder (I.Probe L X)
    where
  le P Q := ∀ (W : L.World) x, W.Has Q x → W.Has P x
  le_refl _ _ _ h := h
  le_trans _ _ _ h k W x e := h W x (k W x e)
  le_antisymm _ _ h k := Cone.Sector.Probe.ext fun W x => ⟨k W x, h W x⟩
variable (P)
def _root_.Cone.Sector.Probe.rep :=
  P.repr.choose
@[simp]
theorem _root_.Cone.Sector.Probe.mk_rep : I.probeMk P.rep = P :=
  Cone.Sector.Probe.ext fun W x => iff_of_eq (P.repr.choose_spec.congrFun W x).symm
theorem _root_.Cone.Sector.Probe.mk_surjective :
    Function.Surjective (I.probeMk : L.Raw X → _) :=
  fun ξ₁ => .intro _ <| Cone.Sector.Probe.mk_rep ξ₁
variable (hx : W.Has P x) (W₁ : L.World) {P}
def _root_.Ultrafilter.Series.World.Has.mono (h : W.Has Q x) (e : P ≤ Q) := e W x h
theorem _root_.Ultrafilter.Series.World.has_mk {P} :
    W.Has (I.probeMk P) x ↔ W.Typed I x ∧ W.Supplies P x :=
  Iff.rfl
theorem _root_.Ultrafilter.Series.World.has_iff :
    W.Has P x ↔ W.Typed I x ∧ W.Supplies P.rep x := by
  simp [Ultrafilter.Series.World.has_mk.symm]
section
include hx
theorem _root_.Ultrafilter.Series.World.Has.typed : W.Typed I x :=
  Ultrafilter.Series.World.has_iff.mp hx
theorem _root_.Ultrafilter.Series.World.Has.congr (h : ∀ᶠ i in u, x i = a i) : W.Has P a := by
  rw [Ultrafilter.Series.World.has_iff] at hx ⊢
  exact ⟨hx.1.congr h, hx.2.congr h⟩
end
theorem _root_.Ultrafilter.Series.World.has_const (P : I.Probe L X) (f : ∀ i, _) :
    W₁.Has P fun i _ => f i :=
  Ultrafilter.Series.World.has_iff.mpr
    ⟨Ultrafilter.Series.World.typed_const .., .of_forall fun _ => .of_forall fun _ _ => rfl,
      .of_forall fun _ => Ultrafilter.Series.Ctx.supplies_const ..⟩
@[simp]
theorem _root_.Ultrafilter.Series.World.has_zero : W.Has P 0 :=
  W.has_const ..
section
include hx
theorem _root_.Ultrafilter.Series.World.Has.add (hx' : W.Has P a) : W.Has P (x + a) := by
  rw [Ultrafilter.Series.World.has_iff] at hx hx' ⊢
  exact ⟨hx.1.add hx'.1, hx.2.add hx'.2⟩
theorem _root_.Ultrafilter.Series.World.Has.neg : W.Has P (-x) := by
  rw [Ultrafilter.Series.World.has_iff] at hx ⊢
  exact .intro hx.1.map.infer1 hx.2.neg
theorem _root_.Ultrafilter.Series.World.Has.sub (hx' : W.Has P a) : W.Has P (x - a) := by
  simpa [sub_eq_add_neg] using hx.add hx'.neg
end
theorem _root_.Ultrafilter.Series.World.has_sum {x : a → _} :
    (∀ j ∈ d, W.Has P (x j)) → W.Has P (∑ j ∈ d, x j) :=
  Finset.sum_induction x _ (fun _ _ => Ultrafilter.Series.World.Has.add)
    Ultrafilter.Series.World.has_zero
theorem _root_.Cone.Sector.Probe.mk_le_mk {P Q} :
    I.probeMk P ≤ I.probeMk Q ↔
      ∀ C [Finite.Each C] [Nonempty.Each C] (Γ : L.Ctx C) (x : ∀ i, C i → X i),
        Γ.Typed I x → Γ.Supplies Q x → Γ.Supplies P x := by
  constructor
  intro h C _ _ Γ x hx hq
  exact
    Ultrafilter.Series.World.generic_supplies.mp
      (h.infer2
          ⟨(fun h =>
                Ultrafilter.Series.World.local_atom.mp
                  (le_rfl.lift_local (h.mono fun _ => Cone.Env.local_atom.mpr)))
              hx,
            Ultrafilter.Series.World.generic_supplies.mpr hq⟩).2
  exact fun h W x ⟨hx, hq⟩ =>
    ⟨hx, hx.1, (hx.2.and hq.2).mono fun _ hc => h.infer1 _ _ hc.1 hc.2⟩
def _root_.Cone.Sector.Probe.tapSeq (s : ι → Plane) : I.Probe L X :=
  I.probeMk (Ultrafilter.Series.Raw.tap s)
def _root_.Plane.probeTap (a : Plane) : I.Probe L X :=
  Cone.Sector.Probe.tapSeq a
variable (P)
def _root_.Cone.Sector.Probe.res J :=
  Cone.Sector.probeMk J P.rep
def _root_.Cone.Sector.Probe.pi {κ} [Finite κ] {Y : κ → TyOn ι} [∀ j i, Finite <| Y j i]
    [∀ j i, AddCommGroup <| Y j i] (Q : ∀ j, I.Probe L <| Y j) := letI := Fintype.ofFinite
  I.probeMk (Ultrafilter.Series.Raw.pi (Q · |>.rep))
def _root_.Ultrafilter.Series.probeOfBody (L : u.Series) I {X} [FiniteGroups X]
    (b : ∀ i, Cone.PriceModel.Body (L.lab i) <| X i) : Cone.Sector.Probe L I X :=
  if h : L.probeCalculusValid b then I.probeMk h.rawOfBody else Plane.probeTap 0
def _root_.Cone.Sector.Probe.shiftSeq s :=
  I.probeMk (P.rep.shift s)
def _root_.Cone.Sector.Probe.shift a :=
  P.shiftSeq fun _ => a
theorem _root_.Ultrafilter.Series.probeCalculusValid.mk_ofBody
    {b : ∀ i, Cone.PriceModel.Body _ <| X i} (h : L.probeCalculusValid b) :
    I.probeMk h.rawOfBody = L.probeOfBody I b := by grind [Ultrafilter.Series.probeOfBody]
variable (Q₁ : Cone.Sector.Probe L J Y) {P}
theorem _root_.LE.le.has_res (h : J ≤ I) :
    W.Has (P.res J) x ↔ W.Typed J x ∧ W.Has P x := by
  rw [Ultrafilter.Series.World.has_iff (P := P)]
  use fun hx => ⟨hx.1, hx.1.mono h, hx.2⟩, fun hx => .intro hx.1 hx.2.2
theorem _root_.LE.le.mk_res : J ≤ I → J.probeMk P₁ = (I.probeMk P₁).res J := fun h => by
  apply Cone.Sector.Probe.ext
  intros
  rw [h.has_res]
  use fun hx => ⟨hx.1, hx.1.mono h, hx.2⟩, fun hx => .intro hx.1 hx.2.2
theorem _root_.Function.shiftSeq_surjective s :
    Function.Surjective fun W : Ultrafilter.Series.World L => W.shiftSeq s :=
        fun W => ⟨W.shiftSeq <| -s, by simp [Ultrafilter.Series.World.shiftSeq_shiftSeq]⟩
theorem _root_.Ultrafilter.Series.World.has_tapSeq :
    W.Has (Cone.Sector.Probe.tapSeq d : I.Probe L X) x ↔ W.Typed I x ∧ W.AtSeq d x := by
  rw [Cone.Sector.Probe.tapSeq, Ultrafilter.Series.World.has_mk,
    Ultrafilter.Series.World.supplies_tap]
theorem _root_.Ultrafilter.Series.World.has_tap :
    W.Has (a.probeTap : Cone.Sector.Probe L I X) x ↔ W.Typed I x ∧ W.At a x :=
  Ultrafilter.Series.World.has_tapSeq
theorem _root_.Ultrafilter.Series.World.has_shiftSeq :
    (W.shiftSeq d).Has (P.shiftSeq d) x ↔ W.Has P x := by
  simp [Cone.Sector.Probe.shiftSeq, Ultrafilter.Series.World.has_mk,
    Ultrafilter.Series.World.supplies_shift, Ultrafilter.Series.World.has_iff.symm]
theorem _root_.Ultrafilter.Series.World.has_shift :
    (W.shift a).Has (P.shift a) x ↔ W.Has P x :=
  Ultrafilter.Series.World.has_shiftSeq
theorem _root_.Cone.Sector.Probe.mk_shift s :
    I.probeMk (P₁.shift s) = (I.probeMk P₁).shiftSeq s := Cone.Sector.Probe.ext
        <| s.shiftSeq_surjective.forall.2 fun W => by
      simp [Ultrafilter.Series.World.has_shiftSeq, Ultrafilter.Series.World.has_mk,
      Ultrafilter.Series.World.supplies_shift]
abbrev _root_.Ultrafilter.Series.Raw.ask (P : L.Raw X) (Q : L.Raw Y) (f : (∀ i, X i →+ Y i)) := {
    P.prod
      Q with
    b := fun i => ((P.prod Q).b i).comap fun a => ((a.1, f i a.1), a.2)
    valid :=
      Ultrafilter.Series.probeCalculusValid.valid_comap (P.prod Q).valid
          (by simp) fun _ _ => by simp }
abbrev _root_.Ultrafilter.Series.Raw.tr (I : Cone.Sector) (Q : L.Raw Y)
    (f : ∀ i, X i →+ Y i) : L.Raw Y where
  Y i := _
  B i := _
  addB i := I.additiveEnv_atom.prod ((P₁.prod Q).addB i)
  b i := ((P₁.prod Q).b i).comap fun a => ((a.2.1, a.1 + f i a.2.1), a.2.2)
  valid := Ultrafilter.Series.probeCalculusValid.valid_comap (P₁.prod Q).valid (by simp_all
      [add_add_add_comm]) fun i e => by grind
section
variable (f P)
def _root_.Cone.Sector.Probe.ask :=
  I.probeMk (P.rep.ask Q₁.rep f)
def _root_.Cone.Sector.Probe.tr :=
  J.probeMk (P.rep.tr I Q₁.rep f)
def _root_.Cone.Sector.Probe.pull :
    I.Probe L Y → Plane → (∀ i, X i →+ Y i) → I.Probe L X := fun P a =>
  a.probeTap.ask P
def _root_.Cone.Sector.Probe.transfer (Q : I.Probe L Y) f (P : I.Probe L X) :=
  P.tr Q f
end
def _root_.Ultrafilter.Series.World.send (f : ∀ i, X i →+ Y i) : W₁.Val X →+ W₁.Val Y
    where
  toFun x i w := f i <| x i w
  map_zero' := by
    ext
    simp
  map_add' _
    _ := by
    ext
    simp
section
variable {Q₂ : L.Raw Y} {f P₁} (h : I ≤ J)
include h
theorem _root_.LE.le.has_mk_ask :
    W.Has (I.probeMk (P₁.ask Q₂ f)) x ↔
      W.Has (I.probeMk P₁) x ∧ W.Has (J.probeMk Q₂) (W.send f x) := by
  constructor
  intro ⟨hx, hs⟩
  let ⟨z, hz, hf⟩ := Ultrafilter.Series.World.supplies_iff.mp hs
  let ⟨hp, hq⟩ :=
    Ultrafilter.Series.World.supplies_prod.mp <|
      Ultrafilter.Series.World.supplies_iff.mpr
        ⟨z, hz, Ultrafilter.Series.World.free_comap.mp hf |>.2⟩
  exact ⟨.intro hx hp, ⟨(hx.mono h).map fun i => f i, by assumption⟩⟩
  intro ⟨.intro hx hp, _, hq⟩
  let ⟨z, hz, hf⟩ :=
    Ultrafilter.Series.World.supplies_iff.mp <|
      Ultrafilter.Series.World.supplies_prod.mpr <| .intro hp hq
  exact ⟨hx, by
    exact
    Ultrafilter.Series.World.supplies_iff.mpr
      ⟨z, hz, Ultrafilter.Series.World.free_comap.mpr ⟨hx.1.pair hz.1, hf⟩⟩⟩
end
variable (h : I ≤ J)
section
variable {f Q₁}
include h
theorem _root_.LE.le.has_ask :
    W.Has (P.ask Q₁ f) x ↔ W.Has P x ∧ W.Has Q₁ (W.send f x) := by
  simp [Cone.Sector.Probe.ask, h.has_mk_ask]
theorem _root_.LE.le.has_tr :
    W.Has (P.tr Q₁ f) y ↔ ∃ x, W.Has P x ∧ W.Has Q₁ (y - W.send f x) := by
  conv_rhs => rw [P.mk_rep.symm, Q₁.mk_rep.symm]
  constructor
  intro ⟨hy, hs⟩
  let ⟨xz, hxz, hf⟩ := Ultrafilter.Series.World.supplies_iff.mp hs
  let ⟨hx, hz⟩ := Ultrafilter.Series.World.local_prod.mp hxz
  have := Ultrafilter.Series.World.local_atom.mp hx
  let ⟨hp, hq⟩ :=
    Ultrafilter.Series.World.supplies_prod.mp <|
      Ultrafilter.Series.World.supplies_iff.mpr
        ⟨_, hz, Ultrafilter.Series.World.free_comap.mp hf |>.2⟩
  refine ⟨_, Ultrafilter.Series.World.Has.neg (.intro this hp), ?_⟩
  simpa only [map_neg, sub_neg_eq_add] using ⟨hy.add ((this.mono h).map _), hq⟩
  intro ⟨x, hx, hq⟩
  have ⟨hx, hp⟩ := hx.neg
  have ⟨hy, hq⟩ := hq
  have := hy.sub ((hx.mono h).map fun i => f i)
  simp [Ultrafilter.Series.World.send, Pi.sub_def] at this
  rw [sub_eq_add_neg, map_neg.infer2.symm] at hq
  let ⟨z, hz, hf⟩ :=
    Ultrafilter.Series.World.supplies_iff.mp <|
      Ultrafilter.Series.World.supplies_prod.mpr <| .intro hp hq
  use this
  exact
    Ultrafilter.Series.World.supplies_iff.mpr
      ⟨_,
        Ultrafilter.Series.World.local_prod.mpr
          ⟨Ultrafilter.Series.World.local_atom.mpr hx, hz⟩,
        Ultrafilter.Series.World.free_comap.mpr ⟨this.1.pair (hx.1.pair hz.1), hf⟩⟩
end
theorem _root_.Ultrafilter.Series.World.has_pull {P : I.Probe L Y} {f} :
    W.Has (P.pull a f) x ↔
      W.Has (a.probeTap : (I.Probe L X)) x ∧ W.Has P fun i w => f i (x i w) :=
  le_rfl.has_ask
theorem _root_.Ultrafilter.Series.World.has_transfer {Q f} :
    W.Has (Q.transfer f P) y ↔
      ∃ x, W.Has P x ∧ W.Has Q fun i w => y i w - f i (x i w) :=
  le_rfl.has_tr
def _root_.Cone.Sector.Probe.patch (P : I.Probe L X)
    (Q : Cone.Sector.Probe L J X) :=
  P.tr Q fun _ => .id _
section
variable {Q₂ : J.Probe L X}
include h
theorem _root_.LE.le.has_ask_id :
    W.Has (P.ask Q₂ fun _ => .id _) x ↔ W.Has P x ∧ W.Has Q₂ x :=
  h.has_ask
theorem _root_.LE.le.has_patch :
    W.Has (P.patch Q₂) x ↔ ∃ y, W.Has P y ∧ W.Has Q₂ (x - y) :=
  h.has_tr
end
instance : Lattice (I.Probe L X) where
  sup P Q := P.ask Q fun _ => .id _
  inf P Q := P.patch Q
  le_sup_left _ _ _ _ h := le_rfl.has_ask_id.mp h |>.1
  le_sup_right _ _ _ _ h := le_rfl.has_ask_id.mp h |>.2
  sup_le _ _ _ h k _ _ hx := le_rfl.has_ask_id.mpr ⟨hx.mono h, hx.mono k⟩
  inf_le_left _ _ _ x h := le_rfl.has_patch.mpr ⟨x, h, by simp⟩
  inf_le_right _ _ _ _ h := le_rfl.has_patch.mpr ⟨0, Ultrafilter.Series.World.has_zero, by simpa⟩
  le_inf _ _ _ h k _ _
    hx := by
    let ⟨y, hy, hz⟩ := le_rfl.has_patch.mp hx
    simpa using hz.mono k |>.add <| hy.mono h
@[simp]
theorem _root_.Ultrafilter.Series.World.has_sup :
    W.Has (P ⊔ Q) x ↔ W.Has P x ∧ W.Has Q x :=
  le_rfl.has_ask_id
theorem _root_.Ultrafilter.Series.World.has_inf :
    W.Has (P ⊓ Q) x ↔ ∃ y, W.Has P y ∧ W.Has Q (x - y) :=
  le_rfl.has_patch
theorem _root_.Ultrafilter.Series.World.has_sup' {d : Finset a} {hd} {P : a → I.Probe L X} :
    W.Has (d.sup' hd P) x ↔ ∀ j ∈ d, W.Has (P j) x := by
  induction hd using Finset.Nonempty.cons_induction
  simp
  simp_all
end
variable {X Y C : TyOn ι} [FiniteFamily C] {I a} [FiniteGroups X] [FiniteGroups Y] (P₂ : L.Raw X) (P
  : L.Raw X)
@[simps]
def _root_.Ultrafilter.Series.Raw.port (I : Cone.Sector) : L.Ctx fun i => X i × P.Y i :=
  .mk (fun i => (I.atom _).prod <| P.B i) P.b P.sep
def _root_.Ultrafilter.Series.Raw.len I :=
  (P₂.port I).price - P₂.seed.price
theorem _root_.Ultrafilter.Series.Raw.typed_port I : P₂.port I |>.Typed I fun _ => Prod.fst :=
  .of_forall fun _ => Cone.Env.local_atom.mp Cone.Env.local_fst
theorem _root_.Ultrafilter.Series.Raw.supplies_port I :
    P₂.port I |>.Supplies P₂ fun _ => Prod.fst :=
  Ultrafilter.Series.Ctx.Occurs.supplies
    ⟨_, .of_forall fun _ => Cone.Env.local_snd,
      P₂.valid.free_valid
        (.of_forall fun _ => by
          use 0
          simp
          exact Cone.PriceModel.Body.comap_id.infer1.symm)⟩
def _root_.Ultrafilter.Series.Ctx.portSwap {A G U V} [AddCommGroup G] (x : A → G) :
    (A × G × V) × U ≃ (A × G × U) × V
    where
  toFun z := ((z.1.1, (x z.1.1 + z.1.2.1, z.2)), z.1.2.2)
  invFun z := ((z.1.1, -x z.1.1 + z.1.2.1, z.2), z.1.2.2)
  left_inv _ := by simp
  right_inv _ := by simp
variable {Γ : L.Ctx C} {x : ∀ i, C i → X i} {Q}
theorem _root_.Ultrafilter.Series.Raw.port_mixed (hx : Γ.Typed I x) (hq : Γ.Supplies Q x) :
    (Γ.prod (Q.port I)).inc P (fun i z => x i z.1 + z.2.1) + Q.len I =
          (P.port I).inc Q (fun _ => Prod.fst) + P.len I := by
  have : (Γ.prod (P.port I)).inc Q (fun i z => -x .. + z.2.1) = P.port.infer1.inc .. :=
    ((hq.neg.ext (Γ.prod_ext_left (P.port I))).inc_add _).trans
      (Ultrafilter.Series.Ctx.inc_prod_right ..)
  have aux :
    ((Γ.prod (P.port I)).att Q fun i z => -x i z.1 + z.2.1).Iso
      ((Γ.prod (Q.port I)).att P fun i z => x i z.1 + z.2.1)
      (Ultrafilter.Series.Ctx.portSwap <| x ·)
  constructor
  refine hx.mono fun i hi => Cone.Env.isIso_iff.mpr <| .intro ?_ ?_
  exact fun J _ _ ⟨⟨hc, hy, hv⟩, hu⟩ => ⟨⟨hc, I.additiveEnv_atom.add
      (Cone.Env.local_atom.mpr hi hc) hy, hu⟩, hv⟩
  intro J _ _ ⟨⟨hc, hy, hu⟩, hv⟩
  use
    ⟨hc, I.additiveEnv_atom.add (I.additiveEnv_atom.neg
        (Cone.Env.local_atom.mpr hi hc)) hy, hv⟩,
    hu
  exact Filter.Eventually.of_forall fun _ => by
    simp [Function.comp_def, Ultrafilter.Series.Ctx.portSwap]
    grind
  rw [this.symm, Ultrafilter.Series.Ctx.inc, Ultrafilter.Series.Ctx.inc, aux.price,
    Ultrafilter.Series.Ctx.price_prod, Ultrafilter.Series.Ctx.price_prod]
  unfold Ultrafilter.Series.Raw.len
  abel
theorem _root_.Ultrafilter.Series.Raw.port_reciprocity Q I :
    ((Q.port I).inc P fun _ => Prod.fst) + Q.len I =
      ((P.port I).inc Q fun _ => Prod.fst) + P.len I := by
  norm_num [←
      P.port_mixed (.of_forall fun _ _ _ _ => rfl : P.seed.Typed I fun i _ => (0 : X.infer1))
        (Ultrafilter.Series.Ctx.supplies_const ..),
    Ultrafilter.Series.Ctx.inc_prod_right]
def _root_.Ultrafilter.Series.Raw.inc_le_port (hx : Γ.Typed I x) (hq : Γ.Supplies Q x) :
    Γ.inc P x ≤ (Q.port I).inc P fun _ => Prod.fst := by
  apply
    le_trans.infer1
      (le_of_eq
        (add_right_cancel
          ((P.port_mixed hx hq).trans (Ultrafilter.Series.Raw.port_reciprocity.infer3 |>.symm))))
  let Δ := Q.port I
  let ⟨t, ht, k⟩ :=
    ((Filter.eventually_ge_atTop 0).and (Δ.supplies_shift_up P fun _ => Prod.fst)).exists
  apply le_trans.infer1 <| Γ.inc_prod_shift_le.infer3 ht
  rw [← Γ.inc_prod_left (Δ.shift _)]
  have := (k.ext Γ.prod_ext_right.infer1).inc_add fun i p => x i p.1
  rw [add_comm] at this
  exact le_of_eq this.symm
variable (P : Cone.Sector.Probe L I X)
section
def _root_.Cone.Sector.Probe.len :=
  P.rep.len I
theorem _root_.Cone.Sector.Probe.len_def : P.len = P.rep.len I :=
  rfl
theorem _root_.Cone.Sector.Probe.port_inc_eq_zero {P Q : L.Raw X} :
    (Q.port I).inc P (fun _ => Prod.fst) = 0 ↔ I.probeMk P ≤ I.probeMk Q := by
  rw [Cone.Sector.Probe.mk_le_mk]
  constructor
  intro h _ _ _ Γ x hx hq _ _ _ Δ f he
  exact le_antisymm ((P.inc_le_port (hx.ext he) (hq.ext he)).trans h.le) Δ.inc_nonneg.infer2
  exact fun h => h.infer1 _ _ (Q.typed_port I) (Q.supplies_port I) |>.inc
theorem _root_.Cone.Sector.Probe.len_mk I (P : L.Raw X) : (I.probeMk P).len = P.len I := by
  have := P.port_reciprocity (I.probeMk P).rep I
  rwa [Cone.Sector.Probe.port_inc_eq_zero.mpr <| by simp,
    Cone.Sector.Probe.port_inc_eq_zero.mpr (by simp), zero_add, zero_add] at this
variable {P₁ Q : I.Probe L X} (h : P₁ ≤ Q)
theorem _root_.LT.lt.len_strictMono :
    StrictMono (Cone.Sector.Probe.len : I.Probe L X → u.Asymptotic) :=
        Cone.Sector.Probe.mk_surjective.forall₂.2 fun P Q h => by grind
        [Q.port_reciprocity, Cone.Sector.Probe.port_inc_eq_zero.mpr,
        lt_of_le_of_ne ((P.port I).inc_nonneg _ _)
            (Ne.symm (h.not_ge.mt Cone.Sector.Probe.port_inc_eq_zero.mp)),
        Cone.Sector.Probe.len_mk]
theorem _root_.LE.le.len_mono :
    Monotone (Cone.Sector.Probe.len : I.Probe L X → u.Asymptotic) :=
  LT.lt.len_strictMono.monotone
def _root_.LE.le.eq_of_len hl :=
  h.eq_or_lt.resolve_right fun k => k.len_strictMono.ne hl
def _root_.LE.le.eq_of_len_le hl :=
  h.eq_of_len (h.len_mono.le_antisymm hl)
end
variable (Q₂ : L.Raw Y) (f : ∀ i, X i →+ Y i)
theorem _root_.Ultrafilter.Series.Raw.seed_ask : (P₂.ask Q₂ f).seed = (P₂.prod Q₂).seed :=
    Ultrafilter.Series.Ctx.ext rfl <| funext (by simp [Function.comp_def])
def _root_.Ultrafilter.Series.Raw.trEquiv i :
    Y i × X i × P₂.Y i × Q₂.Y i ≃ (X i × P₂.Y i) × Y i × Q₂.Y i
    where
  toFun z := ((z.2.1, z.2.2.1), (z.1 + f i z.2.1, z.2.2.2))
  invFun z := (z.2.1 - f i z.1.1, (z.1.1, (z.1.2, z.2.2)))
  left_inv _ := by simp
  right_inv _ := by simp
def _root_.Cone.Sector.Probe.cap a :=
  P.len - (Plane.probeTap a : Cone.Sector.Probe L I X).len
variable (Q₁) {P₁ Q : Cone.Sector.Probe L I X}
def _root_.Cone.Sector.Probe.defect :=
  (P ⊔ Q₁).len - Q₁.len
def _root_.Cone.Sector.Probe.Close d :=
  P.defect Q₁ ≤ d ∧ Q₁.defect P ≤ d
theorem _root_.Cone.Sector.Probe.len_ask_add_tr (Q : a.Probe L Y) f (h : I ≤ a) : (P.ask Q f).len
    + (P.tr Q f).len = P.len + Q.len := by
  simp [Cone.Sector.Probe.ask, Cone.Sector.Probe.tr, Cone.Sector.Probe.len_mk, P.len_def,
    Q.len_def]
  let P := P.rep
  let Q := Q.rep
  unfold Ultrafilter.Series.Raw.len
  rw [show P.tr.infer3.seed = (P.ask Q f).port I
      by
      exact Ultrafilter.Series.Ctx.ext rfl <| funext fun i => by simp [Function.comp_def],
    ((.mk (.of_forall fun i =>
            Cone.Env.isIso_iff.mpr
              ⟨by
                refine fun _ _ _ ⟨hy, hx, hp, hq⟩ => ⟨.intro hx hp, ?_⟩
                exact ⟨fun k => congrArg₂ _ (hy k) (congrArg _ (hx (h.trans k))), by assumption⟩, by
                intro _ _ _ ⟨.intro hx hp, hy, hq⟩
                use fun k => congrArg₂ _ (hy k) (congrArg _ (hx (h.trans k))), hx, hp, hq⟩)
          <| .of_forall fun i => by
            simp
            rfl) :
        ((P.port I).prod (Q.port a)).Iso ((P.tr ..).port a) (P.trEquiv Q f)) |>.price,
    Ultrafilter.Series.Ctx.price_prod, Ultrafilter.Series.Raw.seed_ask,
    Ultrafilter.Series.Raw.seed_price_prod]
  abel
theorem _root_.Cone.Sector.Probe.len_sup_add_len_inf :
    (P ⊔ Q₁).len + (P ⊓ Q₁).len = P.len + Q₁.len :=
  P.len_ask_add_tr.infer2 le_rfl
theorem _root_.Cone.Sector.Probe.defect_mk P (Q : L.Raw X) :
    (Q₁.probeMk P).defect (Q₁.probeMk Q) = (Q.port Q₁).inc P fun _ => Prod.fst := by
  rw [Cone.Sector.Probe.defect, sup_comm]
  change (Cone.Sector.Probe.ask _ _ _).len - _ = _
  rw [← Cone.Sector.Probe.ext fun _ _ => le_rfl.has_mk_ask.trans le_rfl.has_ask.symm,
    Cone.Sector.Probe.len_mk, Cone.Sector.Probe.len_mk, Ultrafilter.Series.Raw.len,
    Ultrafilter.Series.Raw.len, Ultrafilter.Series.Ctx.inc,
    ((.mk (.of_forall fun _ _ _ _ => and_assoc)
          <| .of_forall fun i => by
            simp
            rfl) :
        Q.ask P (fun _ => .id _) |>.port Q₁ |>.Iso _ fun _ => Equiv.prodAssoc.infer3).price,
    Ultrafilter.Series.Raw.seed_ask, Ultrafilter.Series.Raw.seed_price_prod]
  abel
theorem _root_.Cone.Sector.Probe.defect_nonneg : 0 ≤ P.defect Q₁ :=
  sub_nonneg.mpr le_sup_right.len_mono
@[simp]
theorem _root_.Cone.Sector.Probe.defect_eq_zero : P₁.defect Q = 0 ↔ P₁ ≤ Q := by
  rw [Cone.Sector.Probe.defect, sub_eq_zero, sup_eq_right.symm]
  use fun h => le_sup_right.eq_of_len h.symm, congrArg Cone.Sector.Probe.len
@[simp]
theorem _root_.Cone.Sector.Probe.defect_le_zero : P₁.defect Q ≤ 0 ↔ P₁ ≤ Q := by
  rw [Cone.Sector.Probe.defect_eq_zero.symm]
  use (le_antisymm · Cone.Sector.Probe.defect_nonneg.infer2), Eq.le
theorem _root_.Cone.Sector.Probe.defect_self (P₁ : I.Probe L X) : P₁.defect P₁ = 0 :=
  by simp
theorem _root_.LE.le.probeDefect_of_ge : Q ≤ P₁ → P₁.defect Q = P₁.len - Q.len := fun h => by rw
    [Cone.Sector.Probe.defect, sup_eq_left.mpr h]
theorem _root_.Cone.Sector.Probe.defect_eq_sub_inf (P₁ Q : I.Probe L X) :
    P₁.defect Q = P₁.len - (P₁ ⊓ Q).len := by
  grind [Cone.Sector.Probe.defect, Cone.Sector.Probe.len_sup_add_len_inf]
theorem _root_.LE.le.probeDefect_mono {P' Q'} :
    P₁ ≤ P' → Q' ≤ Q → P₁.defect Q ≤ P'.defect Q' := fun hp hq => le_trans (b := P'.defect Q)
        (sub_le_sub_right (LE.le.len_mono
      hp.sup_le_sup_right.infer1) _) (by grind [Cone.Sector.Probe.defect_eq_sub_inf,
        sub_le_sub_left (LE.le.len_mono (inf_le_inf_left _ hq))])
theorem _root_.Cone.Sector.Probe.defect_sup_right R :
    (P ⊔ R).defect (Q₁ ⊔ R) ≤ P.defect Q₁ := by
  convert le_rfl.probeDefect_mono (P₁ := P) le_sup_left using 1
  rw [Cone.Sector.Probe.defect, Cone.Sector.Probe.defect, sup_assoc,
    sup_eq_right.mpr le_sup_right]
theorem _root_.LE.le.defect_tap_right : a.probeTap ≤ P₁ → P₁.defect a.probeTap = P₁.cap a :=
  fun h => h.probeDefect_of_ge
theorem _root_.Cone.Sector.Probe.defect_triangle R :
    P.defect R ≤ P.defect Q₁ + Q₁.defect R := by
  grind [le_of_sub_nonpos, sub_add_eq_sub_sub_swap, sub_nonpos, Cone.Sector.Probe.defect,
    sub_sub_sub_cancel_right,
    Trans.trans le_sup_left.len_mono.sub_le_sub_right.infer1
        Cone.Sector.Probe.defect_sup_right.infer2.infer1]
theorem _root_.Ultrafilter.Series.World.Typed.has_of_approx :
    W.Typed I a →
      (∀ ε, 0 < ε → ∃ Q, W.Has Q a ∧ P₁.defect Q ≤ u.asymptoticConst ε) →
        W.Has P₁ a := fun hx h => by
          rw [Ultrafilter.Series.World.has_iff]
          use hx, hx.1
          filter_upwards [W.eventually_root_le, hx.1, hx.2] with c hc r ht
          intro D _ _ Δ f he
          refine
            le_antisymm (Ultrafilter.Asymptotic.le_of_forall_le_add_const fun ε hε => ?_)
              Δ.inc_nonneg.infer2
          let ⟨Q, hq, hd⟩ := h ε hε
          grind [(Ultrafilter.Series.Raw.inc_le_port _ ht.ext.infer1 <|
                  Ultrafilter.Series.World.has_iff.mp hq |>.2.eval hc r |>.ext he).trans,
            Cone.Sector.Probe.defect_mk.infer3.symm, Cone.Sector.Probe.mk_rep]
end
section
section
variable {ι u} {L : Ultrafilter.Series u} {W : L.World} {X Y : TyOn ι}
  {A : Cone.Env.Each X} {B : Cone.Env.Each Y} {I} {D : TyOn ι} [FiniteFamily D]
  {Γ : L.Ctx D}
section
theorem _root_.Ultrafilter.Series.Ctx.request_more (Γ : Ultrafilter.Series.Ctx ..) p
    (x : ∀ i, D i → X i) (b : ∀ i, Cone.PriceModel.Body (L.lab i) _) :
    (Γ.more b).request p x = (Γ.request p x).more fun i => b i |>.comap Prod.fst :=
        Ultrafilter.Series.Ctx.ext rfl <| funext fun _ => by simpa using add_right_comm.infer3
variable {b : ∀ i, Cone.PriceModel.Body (L.lab i) <| D i} (h : Γ.Free b)
include h
theorem _root_.Ultrafilter.Series.Ctx.Free.price_add c :
    (Γ.more fun i => b i + c i).price = (Γ.more c).price := by
  simpa [Ultrafilter.Series.Ctx.more_more, add_comm] using (h.ext Γ.more_ext.infer1).price
theorem _root_.Ultrafilter.Series.Ctx.Free.charge p (x : ∀ i, D i → X i) :
    (Γ.more b).charge p x = Γ.charge p x := by
  change (Γ.more.infer1.request p x).price - _ - _ = _
  rw [Ultrafilter.Series.Ctx.charge, Ultrafilter.Series.Ctx.inc,
      Ultrafilter.Series.Ctx.request_more, (h.ext Γ.request_ext.infer2).price, h.price]
end
variable {x}
section
variable [FiniteFamily X] {R S : L.Read A}
  {b : ∀ i, Cone.PriceModel.Body (L.lab i) <| X i}
def _root_.Ultrafilter.Series.Read.Realizes (R : L.Read A)
    (b : ∀ i, Cone.PriceModel.Body (L.lab i) <| X i) :=
  ∀ ⦃D⦄ [Finite.Each D] [Nonempty.Each D] ⦃Γ : L.Ctx D⦄ ⦃x⦄,
    Γ.Assigns A x → Γ.eval R x = (Γ.more fun i => (b i).comap <| x i).price - Γ.price
theorem _root_.Ultrafilter.Series.Read.Realizes.eval_sup (h : R.Realizes b) (hx : Γ.Assigns A x)
    S : Γ.eval (R ⊔ S) x = Γ.eval R x + (Γ.more fun i => (b i).comap <| x i).eval S x := by
  rw [sup_comm, hx.ctxEval_sup, h hx, h (hx.ext Γ.request_ext.infer2)]
  simp [← Function.comp_def, ← Cone.PriceModel.Body.comap_comap,
    ← Ultrafilter.Series.Ctx.request_more]
  unfold Ultrafilter.Series.Ctx.eval Ultrafilter.Series.Ctx.charge Ultrafilter.Series.Ctx.inc
  abel
theorem _root_.Ultrafilter.Series.Read.realizes_bot :
    (⊥ : Ultrafilter.Series.Read L A).Realizes fun _ => 0 := fun D _ _ Γ x hx => by simp
        [hx.eval_bot, Γ.free_zero.price]
theorem _root_.Ultrafilter.Series.Read.Realizes.sup :
    R.Realizes b → S.Realizes I → (R ⊔ S).Realizes fun i => b i + I i := by
  intro h k D _ _ Γ x hx
  simp [h.eval_sup hx, h hx, k (x := x)
      (hx.ext Γ.more_ext.infer1), Ultrafilter.Series.Ctx.more_more]
theorem _root_.Ultrafilter.Series.Read.realizes_finset_sup {d : Finset I} {R : I → L.Read A}
    {b : I → _} (h : ∀ j ∈ d, (R j).Realizes <| b j) :
    d.sup R |>.Realizes fun ξ₁ => ∑ j ∈ d, b j ξ₁ := by
  induction d using Finset.induction
  exact Ultrafilter.Series.Read.realizes_bot
  rename_i hj ih
  simp at h
  simpa [hj] using h.1.sup (ih h.2)
theorem _root_.Ultrafilter.Series.Read.Realizes.cost (h : R.Realizes b) : R.cost
    = u.asymptoticMk fun i => (Cone.PriceModel.bodyTap _ 0 id + b i).cost <| A i := by
  simp [Ultrafilter.Series.Read.cost, h Ultrafilter.Series.assigns_base.infer2,
    Ultrafilter.Series.Ctx.price_base]
  rfl
theorem _root_.Ultrafilter.Series.Read.Realizes.comap [FiniteFamily Y] (h : R.Realizes b) {f} :
    (∀ᶠ i in u, (B i).Local (A i) <| f i) → (R.comap f :
    Ultrafilter.Series.Read L B).Realizes fun i => (b i).comap <| f i :=
  by
  intro hf D _ _ Γ x hx
  erw [hx.eval_comap, h ⟨(hx.1.and hf).mono fun _ h => h.2.comp h.1, hx.2.map f⟩]
  simp
theorem _root_.Ultrafilter.Series.Read.realizes_add_tap_zero_iff (f : ∀ i, X i → Y i) :
    R.Realizes (fun i => Cone.PriceModel.bodyTap _ 0 (f i) + b i) ↔ R.Realizes b := by
  unfold Ultrafilter.Series.Read.Realizes
  congr! 6
  rename_i hx
  simp [← Ultrafilter.Series.Ctx.Free.price_add (hx.2.map f) fun i => b.infer1.comap _]
  rfl
variable (h : R.Realizes b)
include h
def _root_.Ultrafilter.Series.Read.Realizes.add_tap_zero (f : ∀ i, X i → Y i) :=
  Ultrafilter.Series.Read.realizes_add_tap_zero_iff f |>.mpr h
theorem _root_.Ultrafilter.Series.Read.Realizes.congr (hbc : ∀ᶠ i in u, b i = I i) :
    R.Realizes I := by
  refine fun D _ _ Γ x hx => h hx ▸ ?_
  congr 1
  exact Eq.price_congr rfl <| hbc.mono (by simp_all)
theorem _root_.Ultrafilter.Series.Read.Realizes.of_frame
    (he : ∀ ε, 0 < ε → ∀ᶠ i in u, (b i).FrameLE (I i) ε ∧ (I i).FrameLE (b i) ε) :
    R.Realizes I := fun D _ _ Γ x hx => h hx ▸ by
        have p : Ultrafilter.Series.FLE .. := fun ε he' => he ε he' |>.mono fun _ => And.left
        have : Ultrafilter.Series.FLE .. := fun ε he' => he ε he' |>.mono fun _ => And.right
        congr 1
        exact
          le_antisymm
            (Eq.price_le_of_fle rfl
              ((ProbeCalculus.fle_eq (.of_forall fun _ => rfl)).add (p.comap x)))
            (Eq.price_le_of_fle rfl
              ((ProbeCalculus.fle_eq (.of_forall fun _ => rfl)).add (this.comap x)))
theorem _root_.Ultrafilter.Series.Read.Realizes.ub (k : S.Realizes I) {d}
    (he : ∀ᶠ i in u, (b i).FrameLE (I i) <| d i) : R.UB S (u.asymptoticMk d) :=
        fun D _ _ Γ x hx => by
      rw [h hx, k hx, sub_add_eq_add_sub]
      gcongr
      apply Ultrafilter.Asymptotic.mk_mono
      filter_upwards [he, Γ.sep] with i hi hs
      exact hi.comap.infer1.add_left.infer1.cost _ hs.add_right.infer1 hs.add_right.infer1
theorem _root_.Ultrafilter.Series.Read.Realizes.le :
    S.Realizes I → (∀ᶠ i in u, b i ≤ I i) → R ≤ S := by
  exact fun k he => by
    exact
    Ultrafilter.Series.Read.le_iff_ub_zero.mpr <| h.ub k (he.mono fun _ => LE.le.frameLE_of_le)
end
section
variable [FiniteGroups Y] {b : ∀ i, Cone.PriceModel.Body (L.lab i) <| Y i}
abbrev _root_.Ultrafilter.Series.probeCalculusValid.probeRequestOfBody :
    L.probeCalculusValid b → (∀ i, X i → Y i) → L.ProbeRequest X := fun h =>
  .mk _ h.rawOfBody
theorem _root_.Ultrafilter.Series.Read.realizes_mk_ofBody [FiniteFamily X]
    (h : L.probeCalculusValid b) f :
    (Ultrafilter.Series.ProbeRequest.readMk A (h.probeRequestOfBody f)).Realizes fun i =>
      (b i).comap <| f i := by
  intro D _ _ Γ x hx
  simp [hx.eval_mk]
  exact Γ.inc_ofBody h _
end
variable {X₁ Y₁ : Type} [Finite.Each X]
def _root_.Function.tapCode : (X₁ → Y₁) → X₁ → X₁ → ZMod 2 := fun f x z =>
  if f x = f z then 1 else 0
theorem _root_.ProbeCalculus.tapCode_eq {f : X₁ → Y₁} {x x'} :
    f.tapCode x = f.tapCode x' ↔ f x = f x' := by
  refine ⟨fun h => by simpa [Function.tapCode] using h.congrFun x', ?_⟩
  unfold Function.tapCode
  simp_all
abbrev _root_.Ultrafilter.Series.ProbeRequest.tap (s : ι → Plane) (f : ∀ i, X i → Y i) :
    L.ProbeRequest X :=
  Ultrafilter.Series.probeCalculusValid.probeRequestOfBody (ProbeCalculus.valid_tap s)
    (Function.tapCode <| f ·)
variable [Nonempty.Each X]
def _root_.Plane.readTap (a : Plane) (f : ∀ i, X i → Y i) : L.Read A :=
  Ultrafilter.Series.ProbeRequest.readMk A <|
    Ultrafilter.Series.ProbeRequest.tap (Function.const.infer1 a) f
theorem _root_.Ultrafilter.Series.World.sees_tap {f : ∀ i, X i → Y i} :
    W.Sees (I.readTap f : Ultrafilter.Series.Read L A) x ↔
      W.Assigns A x ∧ W.At I fun i w => f i (x i w) := and_congr_right fun _ => by
        rw [Ultrafilter.Series.World.supplies_tap]
        constructor <;> intro h <;>
          exact h.of_factors (.of_forall fun _ => by simp [ProbeCalculus.tapCode_eq])
section
theorem _root_.Plane.realizes_tap a (f : ∀ i, X i → Y i) :
    (a.readTap f : L.Read A).Realizes (Cone.PriceModel.bodyTap _ a <| f ·) :=
        Ultrafilter.Series.Read.realizes_mk_ofBody.infer2.congr <| .of_forall fun _ => by
        simp
        apply le_antisymm <;> apply Cone.PriceModel.Body.tap_mono <;> simp
            [ProbeCalculus.tapCode_eq]
theorem _root_.Ultrafilter.Series.Read.tap_zero (f : ∀ i, X i → Y i) :
    (Plane.readTap 0 f : L.Read A) = ⊥ :=
  Ultrafilter.Series.Read.ext fun W x hx => by
    simp [Ultrafilter.Series.World.sees_tap, hx.zero.map]
theorem _root_.Ultrafilter.Series.Read.cost_tap_atom a :
    (Plane.readTap a fun _ => id :
          Ultrafilter.Series.Read L (Cone.Sector.atom I <| X ·)).cost =
      u.asymptoticMk fun i =>
        (I.width fun r => (Max.max (r.temp a)) 0) * Real.log (Nat.card (X i)) := by
  norm_num [Plane.realizes_tap.infer2.cost, add_comm, ← Cone.PriceModel.Body.taps_singleton,
    ← Cone.PriceModel.Body.taps_union, Cone.Costs.cost_atom _ _ _
        Finset.insert_nonempty.infer2, Cone.Sector.w, Cone.Sector.width]
end
abbrev _root_.Ultrafilter.Series.ProbeRequest.shift (p : L.ProbeRequest X) (s : ι → Plane) :
    L.ProbeRequest X :=
  .mk _ (p.P.shift s) p.f
def _root_.Ultrafilter.Series.Read.raise (R : L.Read A) t :=
  (t.coneUp.readTap fun _ => id) ⊔
    Ultrafilter.Series.ProbeRequest.readMk A (R.rep.shift (Real.coneUp t))
variable {R : L.Read A}
theorem _root_.LE.le.sees_raise (ht : 0 ≤ I) :
    W.Sees (R.raise I) x ↔ (W.shift <| -Real.coneUp I).Sees R x := by
  rw [Ultrafilter.Series.Read.raise]
  conv_rhs => rw [← Ultrafilter.Series.Read.mk_rep R]
  let := W.shiftSeq <| -Real.coneUp I
  rw [Ultrafilter.Series.World.sees_sup, Ultrafilter.Series.World.sees_tap,
    Ultrafilter.Series.World.sees_mk, Ultrafilter.Series.World.sees_mk,
    (by
      change this.Assigns .. ↔ _
      rw [Ultrafilter.Series.World.assigns_shift, neg_neg, Ultrafilter.Series.World.assigns_iff,
        and_assoc]
      exact
        and_congr_right fun _ =>
          ⟨fun h => ⟨Ultrafilter.Series.World.At.cool h fun _ => (by simpa), h⟩, And.right⟩ :
      W.shift.infer1.Assigns .. ↔ W.Assigns .. ∧ W.At ..),
    and_and_and_comm, and_self, and_assoc.symm]
  apply and_congr Iff.rfl
  change _ ↔ this.Supplies ..
  rw [← Ultrafilter.Series.World.supplies_shift (W := W.shiftSeq.infer1),
    Ultrafilter.Series.World.shiftSeq_shiftSeq, neg_add_cancel,
    Ultrafilter.Series.World.shiftSeq_zero]
variable (R) {f}
theorem _root_.LE.le.cost_raise {t} :
    0 ≤ t →
      (R.raise t).cost =
        R.cost + (t.coneUp.readTap fun _ => id : Ultrafilter.Series.Read L A).cost := fun _ => by
          let Γ := L.ctxBase A
          let s := t.coneUp
          have := L.assigns_base A
          let b i := Cone.PriceModel.bodyTap (L.lab i) t.coneUp (@id (X i))
          rw [Ultrafilter.Series.Read.raise, Ultrafilter.Series.Read.cost,
            Plane.realizes_tap.infer2 |>.eval_sup this, add_comm]
          simp
          congr 1
          rw [Ultrafilter.Series.Ctx.Assigns.eval_mk
              (this.ext (Γ.more_ext b) : (Γ.more b).Assigns A fun _ => id),
            (Ultrafilter.Series.Ctx.ext rfl <| funext fun _ => by simp [b, Γ, s, add_comm] :
              Γ.more b = (Γ.shift s).more Γ.b),
            (by change Γ.shift.infer1.At ..
                simpa [Ultrafilter.Series.Ctx.at_shift] using this.2.cool <| by simpa [s] :
                Γ.shift s |>.Free Γ.b).charge]
          exact Γ.inc_shift.infer3
theorem _root_.Plane.eval_move_tap_le (hx : Γ.Assigns A x) a b
    (hf : ∀ᶠ i in u, (A i).Typed I <| f i) (c : ∀ i, Y i → ℝ)
    (hc :
      ∀ᶠ i in u,
        ∀ s : Finset _, (s : Set _) ⊆ Set.range (f i) → ∑ y ∈ s, Real.exp (-c i y) ≤ 1) :
    Γ.eval (a.readTap f : Ultrafilter.Series.Read L A) x ≤
      Γ.eval (b.readTap f : Ultrafilter.Series.Read L A) x +
        u.asymptoticMk fun i =>
          I.width (fun r => (Max.max (r.temp a - r.temp b)) 0) *
            ((∑' z, c i (f i (x i z))) / Nat.card (D i)) := by
  rw [a.realizes_tap f hx, b.realizes_tap f hx, sub_add_eq_add_sub]
  apply Ultrafilter.Asymptotic.mk_mono
  filter_upwards [Γ.sep, (hx.1.and hf).mono fun i h => h.2.comp h.1, hc] with i hg hi hc
  let := f i ∘ x i
  have :=
    Cone.Costs.cost_taps_le (hg.add_right (Cone.PriceModel.bodyTap _ b this)) hi
      (Finset.singleton_nonempty b) (by simp [add_assoc, this]) { a } _ fun s hs =>
      hc s <| hs.trans <| Set.range_comp_subset_range.infer2
  simp [Finset.union_comm, Cone.Sector.w_pair_sub] at this
  simp [Cone.Sector.w, Cone.Sector.width] at this ⊢
  exact
    Trans.trans
      (Cone.Costs.cost_mono.infer1 hg.add_right.infer1 (hg.add_right.infer1.add_right _)
        (add_le_add Cone.PriceModel.Body.le_add.infer2 le_rfl))
      this
theorem _root_.Plane.tap_ub a {f : ∀ i, X i → Y i} : (∀ᶠ i in u, (A i).Typed I <| f i) →
    (a.readTap f : Ultrafilter.Series.Read L A).UB (Plane.readTap 0 f)
      (u.asymptoticMk fun i =>
        I.width (fun r => (Max.max (r.temp a - r.temp 0)) 0) *
          Real.log (Set.range (f i)).ncard) := by
  intro hf D _ _ Γ x hx
  simpa [Nat.card_pos.ne'] using
    a.eval_move_tap_le hx 0 hf (fun i _ => Real.log (Set.range (f i)).ncard) <|
      .of_forall fun i s hs => by
        have : (0 : ℝ) < (Set.range (f i)).ncard := mod_cast Set.ncard_pos .. |>.mpr
            <| Set.range_nonempty.infer1
        simp [Real.exp_neg, this.exp_log, div_eq_mul_inv.infer2.symm, this.div_le_one]
        exact_mod_cast Set.ncard_le_ncard hs
theorem _root_.Filter.Eventually.tap_bound a b (hf : ∀ᶠ i in u, (A i).Typed I <| f i)
    (c : ∀ i, Y i → ℝ)
    (hc :
      ∀ᶠ i in u,
        ∀ s : Finset _, (s : Set _) ⊆ Set.range (f i) → ∑ y ∈ s, Real.exp (-c i y) ≤ 1) :
    (a.readTap f : Ultrafilter.Series.Read L A).Bound (b.readTap f)
      (u.asymptoticMk fun i =>
        I.width (fun r => (Max.max (r.temp a - r.temp b)) 0) *
          ((∑' x, c i (f i x)) / Nat.card (X i))) := fun T => by
            have := L.assigns_base A
            simp only [sup_comm.infer1 T, Ultrafilter.Series.Read.cost, this.ctxEval_sup, add_assoc]
            apply le_rfl.add_le_add
            refine
              le_trans
                  (a.eval_move_tap_le (this.ext (Ultrafilter.Series.Ctx.request_ext _ T.rep _)) b
                      hf c
                    hc) <|
                le_of_eq ?_
            congr
            ext i
            let := Fintype.ofFinite (X i)
            let := Fintype.ofFinite (T.rep.P.Y i)
            simp [Fintype.sum_prod_type, ← Finset.mul_sum]
            field_simp
            simp
end
variable {ι} {u : Ultrafilter ι} {L : u.Series} {X Y : TyOn ι} {A : Cone.Env.Each X}
  {κ b c D} [FiniteFamily D] {Γ : L.Ctx D}
abbrev _root_.Ultrafilter.Series.ProbeRequest.rebody (p : L.ProbeRequest X)
    {b : ∀ i, Cone.PriceModel.Body _ <| p.Y i × p.P.Y i} (h : L.probeCalculusValid b) :
    L.ProbeRequest X :=
  .mk _ { p.P with b, valid := h } p.f
theorem _root_.ProbeCalculus.mix_eq (t : ℝ) (x : u.Asymptotic) : (1 - t) • x + t • x = x := by
  simp [add_smul.infer3.symm]
variable [FiniteFamily X] {R₀ R₁ Rm : L.Read A} {S₀ S₁ Sm t x}
structure _root_.Ultrafilter.Series.Read.Blend t R₀ R₁ Rm where
  p : Ultrafilter.Series.ProbeRequest ..
  (b₁ bm : ∀ i, Cone.PriceModel.Body _ <| p.Y i × p.P.Y i)
  v₁ : L.probeCalculusValid b₁
  vm : L.probeCalculusValid bm
  e₀ : R₀ = p.readMk A
  e₁ : R₁ = Ultrafilter.Series.ProbeRequest.readMk A (p.rebody v₁)
  em : Rm = Ultrafilter.Series.ProbeRequest.readMk A (p.rebody vm)
  slide : ∀ᶠ i in u, Cone.PriceModel.Body.Slide t (p.P.b i) (b₁ i) <| bm i
  «fee» :
    (p.rebody vm).P.seed.price = (1 - t) • p.P.seed.price + t • (p.rebody v₁).P.seed.price
def _root_.Ultrafilter.Series.Read.Interp t R₀ R₁ (Rm : L.Read A) :=
  ∀ ε,
    0 < ε →
      ∃ S₀ S₁ Sm,
        Nonempty ((Ultrafilter.Series.Read.Blend t S₀ S₁) Sm) ∧
          S₀.UB R₀ (u.asymptoticConst ε) ∧
            S₁.UB R₁ (u.asymptoticConst ε) ∧ Rm.UB Sm (u.asymptoticConst ε)
theorem _root_.Ultrafilter.Series.Read.Interp.eval :
    R₀.Interp t R₁ Rm →
      t ∈ Set.Icc 0 1 → Γ.Assigns A x → Γ.eval Rm x ≤ (1 - t) • Γ.eval R₀ x + t • Γ.eval R₁ x := by
  refine fun h ht hx => Ultrafilter.Asymptotic.le_of_forall_le_add_const fun ε hε => ?_
  let ⟨S₀, S₁, ⟨Sm, ⟨k⟩, ⟨h₀, h₁, hm⟩⟩⟩ := h.infer1 hε.half_pos
  apply hm hx |>.trans
  have : Γ.eval Sm x ≤ (1 - t) • Γ.eval S₀ x + t • Γ.eval S₁ x
  simp only [k.e₀, k.e₁, k.em, hx.eval_mk, Ultrafilter.Series.Ctx.inc, smul_sub,
    sub_add_sub_comm, ProbeCalculus.mix_eq, k.fee]
  gcongr
  apply Ultrafilter.Asymptotic.mk_mono
  filter_upwards [k.slide, (Γ.request k.p x).sep, (Γ.request (k.p.rebody k.v₁) x).sep,
    (Γ.request (k.p.rebody k.vm) x).sep] with i hi h₀ h₁ hm
  exact Cone.Costs.cost_slide.infer1 (.add (.refl _) hi.comap.infer1) ht h₀ h₁ hm
  have :=
    this.trans
      (add_le_add (smul_le_smul_of_nonneg_left (h₀ hx) (sub_nonneg.mpr ht.2))
        (smul_le_smul_of_nonneg_left (h₁ hx) ht.1))
  simp [add_add_add_comm, ProbeCalculus.mix_eq] at this
  exact (this.add_le_add le_rfl).trans <| by rw [add_assoc, map_add.infer3.symm, add_halves]
theorem _root_.Ultrafilter.Series.Read.Blend.interp : R₀.Blend t R₁ Rm → R₀.Interp t R₁ Rm :=
    fun h ε hε => by
  refine .intro _ <| .intro _ ⟨_, .intro h, ⟨?_, ?_, ?_⟩⟩
  all_goals
    exact
      Ultrafilter.Series.Read.ub_refl.infer1.weaken
        (Ultrafilter.Asymptotic.const_nonneg.mpr hε.le)
theorem _root_.Real.blend_refl t (R : L.Read A) : Nonempty (R.Blend t R R) :=
  ⟨R.rep, _, _, R.rep.P.valid, R.rep.P.valid, Ultrafilter.Series.Read.mk_rep.infer1.symm,
    Ultrafilter.Series.Read.mk_rep.infer1.symm, Ultrafilter.Series.Read.mk_rep.infer1 |>.symm,
    .of_forall fun _ => .refl _, ProbeCalculus.mix_eq.infer2.symm⟩
variable (h : R₀.Interp t R₁ Rm) (ht : t ∈ Set.Icc 0 1)
include h ht in
theorem _root_.Ultrafilter.Series.Read.Interp.cost : Rm.cost ≤ (1 - t) • R₀.cost + t • R₁.cost :=
  h.eval ht Ultrafilter.Series.assigns_base.infer2
theorem _root_.Ultrafilter.Series.Read.Interp.mono :
    R₀.Interp t R₁ Rm → R₀ ≤ S₀ → R₁ ≤ S₁ → Sm ≤ Rm → S₀.Interp t S₁ Sm := by
  intro h h₀ h₁ hm ε hε
  let ⟨_, _, ⟨_, k, ⟨k₀, k₁, km⟩⟩⟩ := h ε hε
  grind [k₀.mono, k₁.mono, km.mono]
def _root_.Membership.mem.interpLe_sup : Rm ≤ R₀ ⊔ R₁ :=
    Ultrafilter.Series.Read.le_of_eval fun D _ _ Γ x hx he => by
  simpa [he] using
  h.mono (S₀ := R₀ ⊔ R₁) (S₁ := R₀ ⊔ R₁) le_sup_left le_sup_right le_rfl |>.eval ht hx
theorem _root_.Real.interp_refl t (R : L.Read A) : R.Interp t R R :=
  Real.blend_refl .. |>.some.interp
set_option maxHeartbeats 400000 in
theorem _root_.Ultrafilter.Series.Read.Interp.sup :
    R₀.Interp t R₁ Rm →
      S₀.Interp t S₁ Sm → Ultrafilter.Series.Read.Interp t (R₀ ⊔ S₀) (R₁ ⊔ S₁) (Rm ⊔ Sm) := by
  intro h k ε hε
  let ⟨_, _, ⟨_, ⟨bh⟩, ⟨h₀, h₁, hm⟩⟩⟩ := h _ hε.half_pos
  let ⟨_, _, ⟨_, ⟨bk⟩, ⟨k₀, k₁, km⟩⟩⟩ := k _ hε.half_pos
  rw [← add_halves ε, map_add]
  exact
    ⟨_, _, _, by
      let q := bh.p.rebody bh.v₁ |>.join <| bk.p.rebody bk.v₁
      let := bh.p.rebody bh.vm |>.join <| bk.p.rebody bk.vm
      refine .intro <| .mk (bh.p.join bk.p) _ _ q.P.valid this.P.valid ?_ ?_ ?_ ?_ ?_
      exact Trans.trans (bh.e₀.congrArg₂ _ bk.e₀) Ultrafilter.Series.Read.mk_join.symm
      exact Trans.trans (bh.e₁.congrArg₂ _ bk.e₁) Ultrafilter.Series.Read.mk_join.symm
      exact Trans.trans (bh.em.congrArg₂ _ bk.em) Ultrafilter.Series.Read.mk_join.symm
      exact (bh.slide.and bk.slide).mono fun _ h => (h.1.comap _).add (h.2.comap _)
      change this.P.seed.price = _ + t • q.P.seed.price
      simp [this, q, Ultrafilter.Series.Raw.seed_price_prod, bh.fee, bk.fee]
      grind, h₀.sup k₀, h₁.sup k₁, hm.sup km⟩
theorem _root_.Ultrafilter.Series.Read.interp_finset_sup {d : Finset κ} {R₀ : κ → L.Read A} {R₁}
    (h : ∀ j ∈ d, Ultrafilter.Series.Read.Interp t (R₀ j) (R₁ j) <| x j) :
    Ultrafilter.Series.Read.Interp t (d.sup R₀) (d.sup R₁) <| d.sup x := by
  induction d using Finset.induction
  exact t.interp_refl.infer1
  rename_i ih
  simp at h ⊢
  exact h.1.sup (ih h.2)
theorem _root_.Ultrafilter.Series.Read.interp_tap (f : ∀ i, X i → Y i) :
    c = (1 - t) • κ + t • b →
      Ultrafilter.Series.Read.Interp t (κ.readTap f : Ultrafilter.Series.Read L A) (b.readTap f)
        (Plane.readTap c f) := by
  rintro rfl
  refine
    Ultrafilter.Series.Read.Blend.interp
      <| .mk _ _ _ _ _ rfl rfl rfl (by simp [Plane.slide_tap]) ?_
  have e κ :=
    Ultrafilter.Series.Raw.seed_price_ofBody (L := L) (X := fun i => X i → ZMod 2)
      (ProbeCalculus.valid_tap κ)
  simp_all
end
end
variable {a : Plane} {p}
section
variable {ι u} {L : Ultrafilter.Series u} {W : L.World} {X : TyOn ι}
  {A : Cone.Env.Each X} {I J s} {x : W.Val X} [FiniteGroups X]
  {b : ∀ i, Cone.PriceModel.Body (L.lab i) <| X i}
def _root_.Cone.Sector.naked : Cone.Sector → L.probeCalculusValid b → L.Ctx X :=
  fun I h => ⟨fun i => I.atom.infer1, b, h.valid_sep⟩
theorem _root_.Ultrafilter.Series.Raw.naked_iso I (h : L.probeCalculusValid b) :
    (Cone.Sector.naked I h).Iso (h.rawOfBody.port I) fun _ => Equiv.prodPUnit _ :=
  ⟨.of_forall fun _ _ _ _ => ⟨And.left, by solve_by_elim⟩, .of_forall fun _ => rfl⟩
variable {b₂} (P₁ : Cone.Sector.Probe L I X) {P Q : Cone.Sector.Probe L I X}
theorem _root_.Ultrafilter.Series.probeCalculusValid.len_ofBody I (h : L.probeCalculusValid b) :
    (L.probeOfBody I b).len = u.asymptoticMk fun i => (b i).cost (I.atom _) := by
  simp [h.mk_ofBody.symm, Cone.Sector.Probe.len_mk, Ultrafilter.Series.Raw.len,
    Ultrafilter.Series.Raw.naked_iso.infer2.price, Ultrafilter.Series.Raw.seed_price_ofBody]
  rfl
theorem _root_.Cone.Sector.defect_mk_tap I P s :
    (Cone.Sector.probeMk I P).defect (Cone.Sector.Probe.tapSeq s) =
      (Cone.Sector.naked I (ProbeCalculus.valid_tap s) : L.Ctx X).inc P fun _ => id := by
  simpa [Cone.Sector.Probe.tapSeq, Cone.Sector.Probe.defect_mk] using
      Ultrafilter.Series.Raw.naked_iso.infer2 |>.inc P fun _ => id
theorem _root_.Cone.Sector.Probe.len_tapSeq a :
    (Cone.Sector.Probe.tapSeq a : Cone.Sector.Probe L I X).len =
      u.asymptoticMk fun i => I.dot (a i) * Real.log (Nat.card (X i)) := by
  rw [Cone.Sector.Probe.tapSeq, Ultrafilter.Series.probeCalculusValid.mk_ofBody,
    Ultrafilter.Series.probeCalculusValid.len_ofBody.infer1 <| ProbeCalculus.valid_tap a]
  exact congrArg.infer1 <| funext fun i => by rw [Cone.Costs.drift_tap, ProbeCalculus.drift_atom
      <| L.lab i]
theorem _root_.Cone.Sector.Probe.defect_tapSeq a b :
    (Cone.Sector.Probe.tapSeq a : Cone.Sector.Probe L I X).defect
        (Cone.Sector.Probe.tapSeq b) =
      u.asymptoticMk fun i =>
        (I.width fun r => (Max.max (r.temp (a i) - r.temp (b i))) 0) *
          Real.log (Nat.card (X i)) := by
  rw [Cone.Sector.Probe.tapSeq, Cone.Sector.defect_mk_tap]
  simp [Ultrafilter.Series.Ctx.inc_ofBody]
  refine congrArg.infer1 <| funext fun i => ?_
  simp [Cone.Sector.naked]
  have := Cone.PriceModel.Body.taps_union (L.lab i) {a i} {b i} (@id (X i))
  simp at this
  rw [add_comm, this.symm, Cone.Costs.cost_atom _ _ _ Finset.insert_nonempty.infer2,
    Cone.Costs.drift_tap, ProbeCalculus.drift_atom <| L.lab i, sub_mul.infer3.symm,
    Cone.Sector.w_pair_sub]
  simp [Cone.Sector.w, Cone.Sector.width]
theorem _root_.Filter.Eventually.tapSeq_mono
    (h : ∀ᶠ i in u, ∀ r ∈ I, r.temp (s i) ≤ r.temp (b₂ i)) :
    (Cone.Sector.Probe.tapSeq s : Cone.Sector.Probe L I X) ≤ Cone.Sector.Probe.tapSeq b₂ :=
        fun W x => by
      simpa only [Ultrafilter.Series.World.has_tapSeq, Ultrafilter.Series.World.has_tapSeq] using
          fun k => ⟨k.1, k.2.1, (k.2.2.and k.1.2).mono fun _ hc => hc.1.cool_typed hc.2 h⟩
theorem _root_.Cone.Sector.Probe.len_tap a :
    (Plane.probeTap a : Cone.Sector.Probe L I X).len =
      u.asymptoticMk fun i => I.dot a * Real.log (Nat.card (X i)) :=
  Cone.Sector.Probe.len_tapSeq.infer1
theorem _root_.Cone.Sector.Probe.tap_mono (h : ∀ r ∈ I, r.temp a ≤ r.temp p) :
    (a.probeTap : Cone.Sector.Probe L I X) ≤ p.probeTap :=
  Filter.Eventually.tapSeq_mono h
theorem _root_.Cone.Sector.Probe.len_tap_zero :
    (Plane.probeTap 0 : Cone.Sector.Probe L I X).len = 0 := by
  simp [Cone.Sector.Probe.len_tap]
  rfl
attribute [simp] Cone.Sector.Probe.defect_self Ultrafilter.Series.Read.tap_zero
  Cone.Sector.Probe.len_tap_zero
theorem _root_.Cone.Sector.Probe.cap_zero : P₁.cap 0 = P₁.len := by simp [Cone.Sector.Probe.cap]
theorem _root_.Cone.Sector.Probe.exists_tapSeq_le :
    ∃ t : FnR ι, Cone.Sector.Probe.tapSeq (Real.coneUp <| t ·) ≤ P₁ := by
  obtain ⟨P₁, rfl⟩ := P₁.mk_surjective
  let ⟨t, ht⟩ := P₁.port I |>.exists_at
  use t,
    Cone.Sector.Probe.port_inc_eq_zero (Ultrafilter.Series.Ctx.supplies_tap.mpr ht.map.infer1).inc
theorem _root_.Cone.Sector.Probe.exists_le_tapSeq :
    ∃ t : FnR ι, P₁ ≤ Cone.Sector.Probe.tapSeq (Real.coneUp <| t ·) := by
  obtain ⟨P₁, rfl⟩ := P₁.mk_surjective
  obtain ⟨t, ht⟩ := P₁.exists_high_var.infer1
  use t,
    Cone.Sector.Probe.mk_le_mk.mpr fun _ _ _ _ _ hx hs =>
      ht hx <| Ultrafilter.Series.Ctx.supplies_tap.mp hs
omit [FiniteGroups X] in
theorem _root_.Ultrafilter.Series.World.Assigns.assigns_shift_iff (hx : W.Assigns A x) :
    (W.shift a).Assigns A x ↔ W.At (-a) x :=
  Trans.trans Ultrafilter.Series.World.assigns_shift (and_iff_right hx.loc)
theorem _root_.Cone.Sector.Probe.eq_shiftSeq
    (h : ∀ (W : L.World) (x : W.Val X), (W.shiftSeq s).Has P x ↔ W.Has Q x) :
    P = Q.shiftSeq s := Cone.Sector.Probe.ext fun W => by grind
        [Ultrafilter.Series.World.has_shiftSeq, s.shiftSeq_surjective W]
variable (P)
theorem _root_.Cone.Sector.Probe.shiftSeq_zero : P.shiftSeq 0 = P := by
  obtain ⟨P, rfl⟩ := P.mk_surjective
  rw [Cone.Sector.Probe.mk_shift.infer2.symm, Ultrafilter.Series.Raw.shift_zero]
theorem _root_.Cone.Sector.Probe.shiftSeq_shiftSeq a b :
    (P.shiftSeq a).shiftSeq b = P.shiftSeq (a + b) := by
  obtain ⟨P, rfl⟩ := P.mk_surjective
  simp [Cone.Sector.Probe.mk_shift.infer2.symm, Ultrafilter.Series.Raw.shift_shift]
theorem _root_.Cone.Sector.Probe.shiftSeq_tapSeq a b :
    (Cone.Sector.Probe.tapSeq a : Cone.Sector.Probe L I X).shiftSeq b =
      Cone.Sector.Probe.tapSeq (a + b) := Cone.Sector.Probe.eq_shiftSeq (by simp_all
          [Ultrafilter.Series.World.has_tapSeq, Ultrafilter.Series.World.shiftSeq_atSeq]) |>.symm
theorem _root_.Cone.Sector.Probe.defect_shiftSeq a :
    (P₁.shiftSeq a).defect (P.shiftSeq a) = P₁.defect P := by
  revert P₁ P
  exact Cone.Sector.Probe.mk_surjective.forall₂.2 fun P₁ P => by
      simp [← Cone.Sector.Probe.mk_shift, Cone.Sector.Probe.defect_mk]
      exact P.port.infer1.inc_shift.infer3
variable {P}
theorem _root_.Cone.Sector.Probe.shiftSeq_le_shiftSeq_iff :
    P.shiftSeq s ≤ Q.shiftSeq s ↔ P ≤ Q := by
  grind [Cone.Sector.Probe.defect_eq_zero.symm, Cone.Sector.Probe.defect_shiftSeq]
variable (P Q)
theorem _root_.Cone.Sector.Probe.defect_sub_defect :
    P₁.defect P - P.defect P₁ = P₁.len - P.len := by grind [Cone.Sector.Probe.defect]
theorem _root_.Cone.Sector.Probe.shift_zero : P.shift 0 = P :=
  P.shiftSeq_zero
theorem _root_.Cone.Sector.Probe.shift_tap a b :
    (Plane.probeTap a : Cone.Sector.Probe L I X).shift b = Plane.probeTap (a + b) :=
  Cone.Sector.Probe.shiftSeq_tapSeq.infer2
attribute [simp] Cone.Sector.Probe.cap_zero Cone.Sector.Probe.shiftSeq_zero
  Cone.Sector.Probe.defect_shiftSeq Cone.Sector.Probe.shiftSeq_le_shiftSeq_iff
  Cone.Sector.Probe.shift_zero
theorem _root_.Cone.Sector.Probe.len_shift a :
    (P.shift a).len = P.len + (Plane.probeTap a : Cone.Sector.Probe L I X).len := by
  rw [← zero_add a, Cone.Sector.Probe.shift_tap.infer2.symm, sub_eq_iff_eq_add.symm,
      Cone.Sector.Probe.defect_sub_defect.infer2.symm]
  simp [Cone.Sector.Probe.shift, Cone.Sector.Probe.defect_sub_defect]
@[simp]
theorem _root_.Cone.Sector.Probe.defect_shift a :
    (P.shift a).defect (Q.shift a) = P.defect Q :=
  Cone.Sector.Probe.defect_shiftSeq.infer3
variable {P Q} in
@[simp]
theorem _root_.Cone.Sector.Probe.shift_le_shift_iff : P.shift a ≤ Q.shift a ↔ P ≤ Q :=
  Cone.Sector.Probe.shiftSeq_le_shiftSeq_iff
theorem _root_.Cone.Sector.Probe.shift_sup a : (P ⊔ Q).shift a = P.shift a ⊔ Q.shift a :=
    Cone.Sector.Probe.eq_shiftSeq (by simp_all
    [Cone.Sector.Probe.shift, Ultrafilter.Series.World.has_shiftSeq]) |>.symm
def _root_.Cone.Sector.defectAt (I : Cone.Sector) (P Q : L.Raw X) i :=
  let := (I.atom _).prod Q.B.infer1
  ((Q.b i).comap Prod.fst +
            (P.b i).comap fun z : (X i × Q.Y i) × P.Y i => (z.1.1, z.2)).cost
        (this.prod (P.B i)) -
      (Q.b i).cost this -
    ((P.b i).comap fun y => (0, y)).cost P.B.infer1
theorem _root_.Cone.Sector.Probe.defect_eq_mk I (P : L.Raw X) Q :
    (I.probeMk P).defect (I.probeMk Q) = u.asymptoticMk (Cone.Sector.defectAt I P Q) :=
  Cone.Sector.Probe.defect_mk ..
theorem _root_.Cone.Sector.Probe.displacement_le s :
    (P₁.shiftSeq s).defect P₁ ≤ (P.shiftSeq s).defect P := by
  let v (t : FnR ι) := fun i => t i • s i
  let F t := (P₁.shiftSeq (v t)).defect P₁ - (P.shiftSeq (v t)).defect P
  have : F 0 = 0 := by simp [F, v, ← Pi.zero_def]
  suffices F 1 ≤ F 0 by simpa [F, v, ← Pi.zero_def]
  apply zero_le_one.ray_bound.infer1 _ _
  unfold F
  rcases P₁.mk_surjective, P.mk_surjective with ⟨⟨P₁, rfl⟩, ⟨P, rfl⟩⟩
  use fun i r => I.defectAt (P₁.shift (v r)) P₁ i - I.defectAt (P.shift (v r)) P i
  intro
  simp only [Cone.Sector.Probe.mk_shift.infer2.symm, Cone.Sector.Probe.defect_eq_mk]
  rfl
  intro t _
  simp_all
  simp only [F, sub_add_sub_comm, (funext fun _ => add_smul.infer3 : v (t + t) = v t + v t)]
  refine
    sub_le_sub
        (by
          rw [← zero_add <| P₁.shiftSeq (v t + v t) |>.defect P₁, P₁.defect_self.symm]
          obtain ⟨P₁, rfl⟩ := P₁.mk_surjective
          simp only [Cone.Sector.Probe.mk_shift.infer2.symm, Cone.Sector.Probe.defect_mk,
            Ultrafilter.Series.Ctx.inc, Ultrafilter.Series.Raw.seed_shift, sub_add_sub_comm]
          refine
            sub_le_sub (sub_le_sub ?_ le_rfl) Ultrafilter.Series.Ctx.price_shift_double.infer2.ge
          refine
            Ultrafilter.Series.Ctx.price_mid.infer2.infer1 (funext fun _ => by simp)
                (funext fun _ => by simp) <|
              .of_forall fun exact =>
                Cone.PriceModel.Body.Slide.refl.infer1 |>.add <|
                  ProbeCalculus.slide_mid_shift.infer2 |>.comap _) <|
      Cone.Sector.Probe.defect_triangle.infer1 (P.shiftSeq (v t)) _ |>.trans ?_
  rw [Cone.Sector.Probe.shiftSeq_shiftSeq.infer3.symm, Cone.Sector.Probe.defect_shiftSeq]
  use P₁.defect P + P.defect P₁, .of_forall fun t => ?_
  rw [sub_le_iff_le_add, add_right_comm, add_assoc]
  refine
    Trans.trans (Cone.Sector.Probe.defect_triangle.infer2 _)
      (add_le_add Cone.Sector.Probe.defect_shiftSeq.infer3.le
        (Cone.Sector.Probe.defect_triangle.infer1 _ _))
theorem _root_.Cone.Sector.Probe.shiftSeq_mono {a b}
    (h : ∀ᶠ i in u, ∀ r ∈ I, r.temp (a i) ≤ r.temp (b i)) : P.shiftSeq a ≤ P.shiftSeq b := by
  have := Cone.Sector.Probe.displacement_le (P.shiftSeq b) (Cone.Sector.Probe.tapSeq b) (a - b)
  simp_all [Cone.Sector.Probe.shiftSeq_shiftSeq, Cone.Sector.Probe.shiftSeq_tapSeq,
    Cone.Sector.Probe.defect_eq_zero.mpr h.tapSeq_mono]
theorem _root_.Cone.Sector.Probe.shift_mono (h : ∀ r ∈ I, r.temp a ≤ r.temp p) :
    P.shift a ≤ P.shift p :=
  P.shiftSeq_mono h
end
variable {b κ κ₁} (v : Ultrafilter κ) {v₂} {L₁ : κ → Ultrafilter.Series v₂} {X₁ Y₁ : κ → TyOn κ₁}
  {A₂ : ∀ i, ∀ j, Cone.Env (X₁ i j)}
section
variable {ι u} {L : Ultrafilter.Series u} {W : L.World} {X Y : TyOn ι} {I J K s t x} [FiniteGroups
  X] [FiniteGroups Y] {P Q : Cone.Sector.Probe L I X} (f : ∀ i, X i →+ Y i) (F G : I.Probe L Y)
theorem _root_.Plane.tap_le_pull a : a.probeTap ≤ F.pull a f := fun _ _ h =>
  Ultrafilter.Series.World.has_pull.mp h
theorem _root_.Plane.pull_tap a :
    (Plane.probeTap a : Cone.Sector.Probe L I Y).pull a f = a.probeTap := by
  apply le_antisymm.infer1 a.tap_le_pull.infer2
  intro W x hx
  let ⟨ht, ha⟩ := Ultrafilter.Series.World.has_tap.mp hx
  exact
    Ultrafilter.Series.World.has_pull.mpr
      ⟨hx, Ultrafilter.Series.World.has_tap.mpr <| .intro ht.map.infer1 ha.map.infer1⟩
theorem _root_.Cone.Sector.Probe.pull_sup a :
    (F ⊔ G).pull a f = F.pull a f ⊔ G.pull a f := Cone.Sector.Probe.ext <| by grind
        [Ultrafilter.Series.World.has_pull, Ultrafilter.Series.World.has_sup]
theorem _root_.LE.le.probePull_mono {F G : I.Probe L Y} :
    F ≤ G → F.pull a f ≤ G.pull a f := by
  exact fun h => by rw [sup_eq_right.symm, ← Cone.Sector.Probe.pull_sup, sup_eq_right.mpr h]
theorem _root_.Cone.Sector.Probe.shift_pull a b :
    (F.pull a f).shift b = (F.shift b).pull (a + b) f := by
  refine Cone.Sector.Probe.eq_shiftSeq (fun W x => ?_) |>.symm
  change W.shift.infer1.Has .. ↔ _
  grind [Ultrafilter.Series.World.has_pull, Cone.Sector.Probe.shift_tap.infer2.symm,
    Ultrafilter.Series.World.has_shift]
theorem _root_.Cone.Sector.Probe.pull_raise (h : ∀ r ∈ I, r.temp a ≤ r.temp b) :
    F.pull b f = F.pull a f ⊔ b.probeTap := by
  apply Cone.Sector.Probe.ext
  intros
  simp [Ultrafilter.Series.World.has_pull]
  use fun k => .intro ⟨k.1.mono (Cone.Sector.Probe.tap_mono h), k.2⟩ k.1, fun k =>
    .intro k.2 k.1.2
theorem _root_.Cone.Sector.Probe.transfer_le P : F.transfer f P ≤ F := fun _ _ hx =>
  Ultrafilter.Series.World.has_transfer.mpr ⟨0, Ultrafilter.Series.World.has_zero, by simp_all⟩
section
variable (h : Plane.probeTap a ≤ P)
include h
theorem _root_.LE.le.len_transfer :
    (F.transfer f P).len = F.len - (F.pull a f).defect P := by
  simp [Cone.Sector.Probe.transfer, Cone.Sector.Probe.defect,
    (Cone.Sector.Probe.ext <| by
      simp [Ultrafilter.Series.World.has_pull, le_rfl.has_ask]
      tauto : F.pull.infer2 ⊔ P = P.ask F f), sub_sub_eq_add_sub, eq_sub_iff_add_eq,
    add_comm, Cone.Sector.Probe.len_ask_add_tr _ _ _ le_rfl]
theorem _root_.LE.le.pull_transfer : (F.transfer f P).pull a f = P ⊓ F.pull a f := by
  apply Cone.Sector.Probe.ext
  intros
  simp [Ultrafilter.Series.World.has_pull, Ultrafilter.Series.World.has_transfer,
    Ultrafilter.Series.World.has_inf]
  constructor
  exact fun ⟨hx, z, hz, hf⟩ => by use z, hz, hx.sub <| hz.mono h
  exact fun ⟨z, hz, hg⟩ => ⟨by simpa using hg.1.add <| hz.mono h, z, hz, hg.2⟩
theorem _root_.LE.le.le_transfer_iff :
    G ≤ F.transfer f P ↔ G ≤ F ∧ G.pull a f ≤ P := by
  constructor
  intro k
  use k.trans F.transfer_le.infer2, k.probePull_mono.infer1.trans ?_
  exact h.pull_transfer f F ▸ inf_le_left
  refine fun ⟨h₁, h₂⟩ => fun W y => ?_
  rw [Ultrafilter.Series.World.has_transfer]
  intro ⟨x, hx, hy⟩

  simpa [Pi.add_def] using hy.mono h₁ |>.add (Ultrafilter.Series.World.has_pull.mp <| hx.mono h₂).2
end
theorem _root_.Cone.Sector.Probe.defect_pull_le a :
    (F.pull a f).defect (G.pull a f) ≤ F.defect G := by
  have := a.tap_le_pull f G
  grind [LE.le.len_mono <|
        this.le_transfer_iff f F _ |>.mpr ⟨inf_le_left, inf_le_right.probePull_mono f⟩,
    this.len_transfer, F.defect_eq_sub_inf]
section
variable (h : Plane.probeTap a ≤ F)
include h
theorem _root_.Cone.Sector.Probe.cap_pull_le : (F.pull a f).cap a ≤ F.cap a :=
  LE.le.defect_tap_right (a.tap_le_pull f F) ▸
    h.defect_tap_right ▸ a.pull_tap f ▸ Cone.Sector.Probe.defect_pull_le.infer2 _ _
theorem _root_.LE.le.cap_pull_of_surjective (hf : ∀ᶠ i in u, Function.Surjective <| f i) :
    (F.pull a f).cap a = F.cap a := by
  have := le_rfl.len_transfer f F (a := a)
  rw [(by
      apply
        le_antisymm.infer1 <| le_rfl.le_transfer_iff f F _ |>.mpr ⟨h, Plane.pull_tap .. |>.le⟩
      intro W y hy
      rw [Ultrafilter.Series.World.has_transfer]
      let := (Function.invFun <| f ·)
      let ⟨ht, ha⟩ := Ultrafilter.Series.World.has_tap.mp hy
      refine
        ⟨_, Ultrafilter.Series.World.has_tap.mpr ⟨ht.map this, ha.map this⟩,
          Ultrafilter.Series.World.has_zero.congr ?_⟩
      refine hf.mono fun i hi => funext fun _ => ?_
      rw [Function.rightInverse_invFun hi, sub_self]
      rfl :),
    LE.le.defect_tap_right (a.tap_le_pull f F)] at this
  change _ = F.len - a.probeTap.len
  grind
end
variable (P)
@[simp]
theorem _root_.Cone.Sector.Probe.res_self : P.res I = P :=
  P.mk_rep
theorem _root_.LE.le.res_res : J ≤ I → K ≤ J → (P.res J).res K = P.res K := fun h k => by
  apply Cone.Sector.Probe.ext
  intros
  rw [k.has_res, h.has_res, LE.le.has_res <| k.trans h]
  grind [Ultrafilter.Series.World.Typed.mono]
variable (h : J ≤ I) {P}
theorem _root_.LE.le.res_mono : J ≤ I → P ≤ Q → P.res J ≤ Q.res J := fun h W x => by
  simp [h.has_res]
  tauto
theorem _root_.LE.le.res_tap a (h : J ≤ I) : (Plane.probeTap a : Cone.Sector.Probe L I X).res J
    = a.probeTap := h.mk_res.infer1.symm
section
include h
variable (P Q)
theorem _root_.LE.le.defect_res_le : (P.res J).defect (Q.res J) ≤ P.defect Q := by
  revert P Q
  exact Cone.Sector.Probe.mk_surjective.forall₂.2 fun P Q => by simp
      [← h.mk_res, Cone.Sector.Probe.defect_mk,
      Ultrafilter.Series.Raw.inc_le_port _ ((Q.typed_port J).mono fun _ ht => ht.mono h) <|
          Q.supplies_port J]
theorem _root_.Cone.Sector.Probe.res_sup : (P ⊔ Q).res J = P.res J ⊔ Q.res J :=
    Cone.Sector.Probe.ext <| by grind [h.has_res, Ultrafilter.Series.World.has_sup]
end
variable (P)
theorem _root_.Cone.Sector.Probe.res_shiftSeq s :
    J ≤ I → (P.shiftSeq s).res J = (P.res J).shiftSeq s := fun h => by
      obtain ⟨P, rfl⟩ := P.mk_surjective
      simp [← Cone.Sector.Probe.mk_shift, ← h.mk_res]
theorem _root_.Cone.Sector.Probe.res_ask f :
    J ≤ I → (P.ask F f).res J = (P.res J).ask (F.res J) f := fun h => by
      apply Cone.Sector.Probe.ext
      intros
      simp [h.has_res, le_rfl.has_ask]
      use fun h => ⟨.intro h.1 h.2.1, h.1.map.infer1, h.2.2⟩, fun h => ⟨h.1.1, h.1.2, h.2.2⟩
theorem _root_.Cone.Sector.Probe.res_pull a (f : ∀ i, X i →+ _) :
    J ≤ I → (F.pull a f).res J = (F.res J).pull a f := fun h => by simp
        [Cone.Sector.Probe.pull, Cone.Sector.Probe.res_ask _ _ _ h, h.res_tap]
open Topology
variable (P₁ : Cone.Sector.Probe L J X) {P}
theorem _root_.Cone.Sector.Probe.len_split (P : I.Probe L X) (h : I.Split J K) : P.len =
    (P.res J).len + (P.res K).len := by
  let d (Q : I.Probe L X) := Q.len - ((Q.res J).len + (Q.res K).len)
  have : Monotone d
  intro P Q hle
  have :
    (Q.res J).defect (P.res J) + (Q.res K).defect (P.res K) ≤ Q.defect P := by
    refine Ultrafilter.Asymptotic.le_of_forall_le_add_const fun ε hε => ?_
    have auxLemma p q M :
      ∃ a,
        (∀ r ∈ J, r.temp a ≤ 0) ∧
          K.width (fun r => Max.max (q - (p + r.temp a)) 0) * M ≤ ε
    let a (n : ℕ) := (n : ℝ) • !₂[1, -K.lo]
    have ht n r : Real.temp r (a n) = n * (r - K.lo)
    rw [map_smul, smul_eq_mul]
    simp [Real.temp, sub_eq_add_neg]
    let f n r := Max.max (q - (p + Real.temp r (a n))) 0
    obtain ⟨n, hn⟩ :=
      Filter.nonempty_of_mem <|
        (by     rw [← MeasureTheory.integral_zero ..]
                apply
                  MeasureTheory.tendsto_integral_of_dominated_convergence
                      (fun _ => Max.max (q - p) 0) (by fun_prop) <|
                    MeasureTheory.integrable_const.infer1
                refine fun _ => K.measurableSet.ae_restrict_mem.mono fun r hr => ?_
                rw [Real.norm_of_nonneg le_max_right.infer2, ht]
                gcongr
                nlinarith [hr.1]
                erw [← MeasureTheory.Measure.restrict_congr_set MeasureTheory.Ioc_ae_eq_Icc]
                refine measurableSet_Ioc.ae_restrict_mem.mono fun r hr =>
                    tendsto_const_nhds.congr' ?_
                filter_upwards [(tendsto_natCast_atTop_atTop.atTop_mul_const
                        (sub_pos.mpr hr.1)).eventually
                    (Filter.eventually_ge_atTop (q - p))]
                grind : Filter.Tendsto (K.width <| f ·) Filter.atTop <| 𝓝 0) |>.mul_const
              M |>.eventually <| ge_mem_nhds <| (by simpa)
    refine ⟨_, fun r hr => ?_, hn⟩
    rw [ht]
    nlinarith [hr.2, h.2.1]
    let ⟨p, hp⟩ := P.res K |>.exists_tapSeq_le
    let ⟨q, hq⟩ := Q.res K |>.exists_le_tapSeq
    choose s hs hd using fun i => auxLemma.infer1 _ _
    have hj : (P.res J).shiftSeq s ≤ P.res J
    apply le_trans.infer1 Cone.Sector.Probe.shiftSeq_zero.infer1.le
    exact Cone.Sector.Probe.shiftSeq_mono _ (by simp_all)
    let := Q.shiftSeq s
    rw [(by
        have := le_antisymm (Q.displacement_le P s) (P.displacement_le Q s)
        unfold Cone.Sector.Probe.defect at *
        grind [sup_eq_left, sup_left_comm, Cone.Sector.Probe.shiftSeq_le_shiftSeq_iff.mpr hle] :
        Q.defect P = Q.defect (P.shiftSeq s ⊔ P) + this.defect (Q ⊔ P.shiftSeq s)),
      add_assoc]
    apply add_le_add
    simpa [Cone.Sector.Probe.res_sup _ _ h.left_le,
      Cone.Sector.Probe.res_shiftSeq _ _ h.left_le, sup_eq_right.mpr hj] using
      h.left_le.defect_res_le Q (P.shiftSeq s ⊔ P)
    refine
      le_trans ?_
        (add_le_add h.right_le.defect_res_le.infer2
          ((hq.probeDefect_mono <|
                Cone.Sector.Probe.shiftSeq_le_shiftSeq_iff (s := s).mpr hp).trans
            ?_))
    rw [Cone.Sector.Probe.defect_shiftSeq.infer3.symm, (Cone.Sector.Probe.res_sup _ _) h.right_le,
      (Cone.Sector.Probe.res_shiftSeq _ _) h.right_le,
      (Cone.Sector.Probe.res_shiftSeq _ _) h.right_le]
    apply le_trans (Cone.Sector.Probe.defect_triangle.infer1 _ _)
    rw [le_sup_right.probeDefect_of_ge]
    rfl
    rw [Cone.Sector.Probe.shiftSeq_tapSeq, Cone.Sector.Probe.defect_tapSeq]
    refine Ultrafilter.Asymptotic.monotone_mk fun i => ?_
    simpa using hd i
  grind [LE.le.probeDefect_of_ge, LE.le.res_mono, h.left_le, h.right_le]
  have hz s : d (Cone.Sector.Probe.tapSeq s) = 0
  erw [sub_eq_zero, h.left_le.mk_res.infer1.symm, h.right_le.mk_res.infer1.symm]
  have aux a : I.dot a = J.dot a + K.dot a
  have hf : Continuous (Real.temp · a) := by fun_prop
  have e I : Cone.Sector.dot I a = ∫ s in I.lo..I.hi, s.temp a ∂Cone.slopeVol
  rw [I.lt.le.integral_of_le]
  exact MeasureTheory.integral_Icc_eq_integral_Ioc
  rw [e, e, e, h.1, h.2.1, h.2.2,
    intervalIntegral.integral_add_adjacent_intervals hf.intervalIntegrable.infer2
      hf.intervalIntegrable.infer2]
  erw [Cone.Sector.Probe.len_tapSeq, Cone.Sector.Probe.len_tapSeq, Cone.Sector.Probe.len_tapSeq]
  simp only [Ultrafilter.Asymptotic.mk_add, aux, add_mul]
  let ⟨s, hs⟩ := P.exists_tapSeq_le
  let ⟨t, ht⟩ := P.exists_le_tapSeq
  grind [this hs, ‹Monotone d› ht]
theorem _root_.Cone.Sector.Probe.defect_partition (P Q : I.Probe L X) {p} :
    I.Partition p → P.defect Q = ∑ J ∈ p, (P.res J).defect (Q.res J) := fun h => by
      have auxLemma (P : I.Probe L X) : P.len = ∑ J ∈ p, (P.res J).len
      obtain ⟨P, rfl⟩ := P.mk_surjective
      exact
        Trans.trans
          (h.sum (Cone.Sector.probeMk · P |>.len)
            fun _ _ _ s => by
              rw [Cone.Sector.Probe.len_split.infer1 s, s.left_le.mk_res, s.right_le.mk_res])
          (rfl.sum_congr fun _ hj => by rw [LE.le.mk_res.infer1 <| h.le hj])
      rw [Cone.Sector.Probe.defect, auxLemma, auxLemma, Finset.sum_sub_distrib.infer2.symm]
      exact rfl.sum_congr fun _ hj => by
        rw [Cone.Sector.Probe.res_sup.infer2 <| h.le hj]
        rfl
theorem _root_.Cone.Sector.Partition.le_partition (h : I.Partition p) :
    P ≤ Q ↔ ∀ J ∈ p, P.res J ≤ Q.res J := by
  simpa [← Cone.Sector.Probe.defect_eq_zero, Cone.Sector.Probe.defect_partition _ _ h] using
      Finset.sum_eq_zero_iff_of_nonneg fun _ _ => Cone.Sector.Probe.defect_nonneg.infer2
section
include h
theorem _root_.LE.le.defect_local (hout : ∀ K ≤ I, J.Apart K → P.res K ≤ Q.res K) :
    P.defect Q = (P.res J).defect (Q.res J) := by
  induction h using Cone.Sector.subsector_induction with
  | self => simp
  | @split I I' K s h _
    ih =>
    rw [Cone.Sector.Probe.defect_partition.infer2 s.pair,
      Finset.sum_pair ((fun h e => h.not_le e.le) (Cone.Sector.Bisect.apart s)),
      Cone.Sector.Probe.defect_eq_zero.mpr <| hout K s.right_le <| s.apart.mono h le_rfl,
      add_zero, ih, s.left_le.res_res.infer1 h, s.left_le.res_res.infer1 h]
    exact fun U hu ha => by simpa [s.left_le.res_res.infer1 hu] using hout U (hu.trans s.left_le) ha
theorem _root_.LE.le.le_of_res :
    P.res J ≤ Q.res J →
      (∀ K ≤ I, J.Apart K → P.res K ≤ Q.res K) → P ≤ Q := by
  exact fun h₁ h₂ => by grind [h.defect_local h₂, Cone.Sector.Probe.defect_eq_zero]
def _root_.LE.le.eq_of_res (h₁ : _ = Q.res J)
    (h₂ : ∀ K I, _ → P.res K = Q.res K) :=
  le_antisymm (h.le_of_res h₁.le fun K k a => h₂ K k a |>.le)
    (h.le_of_res h₁.ge fun K k a => h₂ K k a)
end
theorem _root_.Cone.Sector.Probe.res_patch P (Q : I.Probe L X) :
    J ≤ I → (P.patch Q).res J = P ⊓ Q.res J := fun h => Cone.Sector.Probe.ext (by
        intros
        simp [h.has_res, h.has_patch, Ultrafilter.Series.World.has_inf]
        refine ⟨fun ⟨ht, y, hp, hq⟩ => ⟨y, hp, ht.sub hp.typed, hq⟩, ?_⟩
        exact fun ⟨y, hp, ht, hq⟩ => ⟨by simpa using ht.add hp.typed, y, hp, hq⟩)
theorem _root_.Cone.Sector.Probe.res_patch_bisect (Q : I.Probe ..) :
    I.Bisect J K → (P₁.patch Q).res K = Q.res K := fun h => by
      apply
        LE.le.eq_of_len
          (h.right_le.res_mono fun _ _ hx =>
            h.left_le.has_patch.mpr ⟨0, Ultrafilter.Series.World.has_zero, by simp_all⟩)
      have := (P₁.len_ask_add_tr Q fun _ => .id _) <| h.left_le
      have len (P₁ : I.Probe L X) :=
        h.elim P₁.len_split fun s => Trans.trans (P₁.len_split s) add_comm.infer2
      rw [(Cone.Sector.Probe.ext <| by
        intros
        rw [h.left_le.has_ask_id, Ultrafilter.Series.World.has_sup, h.left_le.has_res]
        use fun hx => ⟨hx.1, hx.1.typed, hx.2⟩, fun h => ⟨h.1, h.2.2⟩ : P₁.ask .. = P₁ ⊔ Q.res J),
        ← Cone.Sector.Probe.patch, len, Cone.Sector.Probe.res_patch _ _ h.left_le] at this
      grind [P₁.len_sup_add_len_inf]
theorem _root_.LE.le.surgery (Q : I.Probe ..) (h : J ≤ I) : ∃ R : I.Probe L X,
        R.res J = P₁ ∧ ∀ K ≤ I, J.Apart K → R.res K = Q.res K := by
  induction h using Cone.Sector.subsector_induction with
  | self => use P₁, Cone.Sector.Probe.res_self.infer1, fun _ k ha => ha.symm.not_le k
      |>.elim
  | @split I I' K s h he ih =>
    let ⟨R, rj, rk⟩ := ih (Q.res I')
    obtain ⟨p, rfl⟩ := R.mk_surjective
    rw [s.left_le.mk_res] at *
    let p := I.probeMk p
    let S := (p.res I').patch ((Q.res K).patch (p ⊔ Q))
    have si : S.res I' = p.res I'
    rw [Cone.Sector.Probe.res_patch _ _ s.left_le,
      Cone.Sector.Probe.res_patch_bisect.infer2 s.symm]
    exact inf_eq_left.mpr (s.left_le.res_mono le_sup_left)
    have : S.res K = Q.res K
    rw [Cone.Sector.Probe.res_patch_bisect.infer2 s, Cone.Sector.Probe.res_patch _ _
        s.right_le]
    exact inf_eq_left.mpr (s.right_le.res_mono le_sup_right)
    refine .intro S ⟨by rw [← s.left_le.res_res.infer1 h, si, rj], fun U hu ha => ?_⟩
    rcases he U hu ha with hu' | hu'
    rw [← s.left_le.res_res.infer1 hu', si, rk.infer1 hu' ha, s.left_le.res_res.infer1 hu']
    simp [← s.right_le.res_res.infer1 hu', this]
def _root_.Cone.Sector.Probe.focus I a :=
  if h : J ≤ I then (h.surgery P₁ a.probeTap).choose else Plane.probeTap a
theorem _root_.LE.le.res_focus a : J ≤ I → (P₁.focus I a).res J = P₁ := by
  grind [Cone.Sector.Probe.focus]
theorem _root_.Cone.Sector.Probe.res_focus_apart a :
    J ≤ I → K ≤ I → J.Apart K → (P₁.focus I a).res K = a.probeTap := by
  exact fun h k hk => by grind [Cone.Sector.Probe.focus, k.res_tap]
@[simp]
theorem _root_.Cone.Sector.Probe.focus_self (P : I.Probe L X) a : P.focus I a = P :=
  Cone.Sector.Probe.res_self.infer1 |>.symm.trans le_rfl.res_focus.infer2
def _root_.LE.le.eq_focus {P₁} (h : J ≤ I) (hj : Q.res J = P₁) (hk : (∀ K ≤ I, J.Apart K →
    Q.res K = a.probeTap)) := h.eq_of_res (hj.trans h.res_focus.infer2.symm) fun K k ha =>
    Trans.trans (hk K k ha) (Cone.Sector.Probe.res_focus_apart.infer2 h k ha |>.symm)
theorem _root_.Cone.Sector.Probe.focus_focus (P : K.Probe L X) a :
    K ≤ J → J ≤ I → (P.focus J a).focus I a = P.focus I a := by
  refine fun k h => .symm <| h.eq_focus ?_ ?_
  exact
    k.eq_focus ((h.res_res _ k).trans (LE.le.res_focus _ _ (k.trans h))) fun _ l ha =>
      Trans.trans (h.res_res _ l)
        (Cone.Sector.Probe.res_focus_apart.infer2 (k.trans h) (l.trans h) ha)
  exact fun _ l ha =>
    Cone.Sector.Probe.res_focus_apart.infer2 (k.trans h) l (ha.mono k le_rfl)
theorem _root_.Cone.Sector.Probe.defect_focus Q a :
    J ≤ I → (P₁.focus I a).defect (Q.focus I a) = P₁.defect Q := by
  intro h
  rw [h.defect_local, h.res_focus, h.res_focus]
  exact fun K k ha => by simp [Cone.Sector.Probe.res_focus_apart.infer2 h k ha]
theorem _root_.LE.le.focus_mono {P₁ Q : J.Probe L X} :
    J ≤ I → P₁ ≤ Q → P₁.focus I a ≤ Q.focus I a := by
  grind [Cone.Sector.Probe.defect_eq_zero.symm, Cone.Sector.Probe.defect_focus]
theorem _root_.LE.le.focus_le_iff {P₁} :
    J ≤ I → a.probeTap ≤ Q → (P₁.focus I a ≤ Q ↔ P₁ ≤ Q.res J) := by
  refine fun h hq => ⟨fun hp => h.res_focus.infer2 |>.ge.trans (h.res_mono hp), ?_⟩
  exact fun hp => (h.le_of_res <| h.res_focus.infer2 |>.le.trans hp) fun _ k ha => by grind
      [Cone.Sector.Probe.res_focus_apart, k.res_tap, k.res_mono hq]
theorem _root_.LE.le.focus_tap a :
    J ≤ I → (Plane.probeTap a : Cone.Sector.Probe L J X).focus I a = a.probeTap :=
  fun h => (h.eq_focus h.res_tap.infer1 fun _ k _ => k.res_tap.infer1) |>.symm
theorem _root_.LE.le.cap_focus a : J ≤ I → (P₁.focus I a).cap a = P₁.cap a := fun h => by
  rw [Cone.Sector.Probe.cap, h.focus_tap.infer1.symm,
      Cone.Sector.Probe.defect_sub_defect.infer2.symm,
    Cone.Sector.Probe.defect_focus _ _ _ h, Cone.Sector.Probe.defect_focus _ _ _ h,
    Cone.Sector.Probe.defect_sub_defect]
  rfl
theorem _root_.Cone.Sector.Probe.focus_sup Q a :
    J ≤ I → (P₁ ⊔ Q).focus I a = P₁.focus I a ⊔ Q.focus I a := fun h => .symm <| h.eq_focus (by simp
      [Cone.Sector.Probe.res_sup.infer2 h, h.res_focus]) fun K k ha => (by simp
          [Cone.Sector.Probe.res_sup.infer2 k, Cone.Sector.Probe.res_focus_apart.infer2 h k ha])
theorem _root_.Cone.Sector.Probe.shift_focus a b (h : J ≤ I) : (P₁.focus I a).shift b =
    (P₁.shift b).focus I (a + b) := by
  unfold Cone.Sector.Probe.shift
  refine h.eq_focus (by rw [Cone.Sector.Probe.res_shiftSeq.infer2 h, h.res_focus]) fun K k ha => ?_
  rw [Cone.Sector.Probe.res_shiftSeq.infer2 k,
    Cone.Sector.Probe.res_focus_apart.infer2 h k ha]
  exact Cone.Sector.Probe.shift_tap.infer2
theorem _root_.Cone.Sector.Probe.pull_focus (Q : J.Probe L Y) a (f : ∀ i, X i →+ _) :
    J ≤ I → (Q.focus I a).pull a f = (Q.pull a f).focus I a := fun h => h.eq_focus (by rw
        [Cone.Sector.Probe.res_pull _ _ _ h, h.res_focus]) fun K k ha
      => (by rw [Cone.Sector.Probe.res_pull _ _ _ k, Cone.Sector.Probe.res_focus_apart.infer2 h k
          ha,
        Plane.pull_tap])
theorem _root_.LE.le.focus_raise :
    J ≤ I →
      (∀ r ∈ I, r.temp a ≤ r.temp b) → P₁.focus I a ⊔ b.probeTap = (P₁ ⊔ b.probeTap).focus I b := by
  refine fun h hab => h.eq_focus (by rw
      [Cone.Sector.Probe.res_sup.infer2 h, h.res_focus, h.res_tap]) fun K k ha => ?_
  rw [Cone.Sector.Probe.res_sup _ _ k, Cone.Sector.Probe.res_focus_apart _ _ h k ha,
    k.res_tap]
  exact sup_eq_right.mpr <| Cone.Sector.Probe.tap_mono fun r hr => hab r (k hr)
def _root_.Plane.probeMask J b :=
  (Plane.probeTap b : Cone.Sector.Probe L J X).focus I 0
@[simp]
theorem _root_.Cone.Sector.Probe.mask_self b :
    (Plane.probeMask I b : I.Probe L X) = b.probeTap :=
  Cone.Sector.Probe.focus_self.infer2
theorem _root_.Ultrafilter.Series.World.Has.mask_map
    (hx : W.Has (Plane.probeMask J b : Cone.Sector.Probe L I X) x) (h : J ≤ I)
    (f : ∀ i, _ →+ _) :
    W.Has (Plane.probeMask J b : I.Probe L Y) fun i w => f i <| x i w :=
  (le_rfl.has_ask.mp <|
      (by apply h.eq_of_res
          rw [Cone.Sector.Probe.res_ask _ _ _ h, Plane.probeMask, Plane.probeMask,
            h.res_focus.infer2, h.res_focus.infer2]
          exact Plane.pull_tap.infer2
          intro K k ha
          erw [Cone.Sector.Probe.res_ask _ _ _ k,
            Cone.Sector.Probe.res_focus_apart _ _ h k ha,
            Cone.Sector.Probe.res_focus_apart _ _ h k ha]
          exact Plane.pull_tap.infer2 :
          (Plane.probeMask ..).ask (Plane.probeMask J b : Cone.Sector.Probe L ..) f =
            Plane.probeMask J b) ▸
        hx).2
theorem _root_.LE.le.has_mask_of_injective (h : J ≤ I) (f : ∀ i, _ →+ _)
    (hf : ∀ᶠ i in u, Function.Injective <| f i)
    (hx :
      W.Has (Plane.probeMask J b : Cone.Sector.Probe L I Y) fun i w => f i <| x i w) :
    W.Has (Plane.probeMask J b : Cone.Sector.Probe L I X) x := by
  have : W.Typed I x := hx.typed.of_factors <| hf.mono fun _ e _ _ h => e h
  let ⟨c, hc, r⟩ := W.eventually_root_le.and this.1 |>.exists
  let ⟨t, ht⟩ := W.ctx c |>.exists_at
  have key {K} (Q : Cone.Sector.Probe L K X) c : Plane.probeTap c ≤ Q.ask.infer1 f
  intro W z hz
  obtain ⟨hq, hc⟩ := le_rfl.has_ask.mp hz
  exact
    Ultrafilter.Series.World.has_tap.mpr
      ⟨hq.typed, (Ultrafilter.Series.World.has_tap.mp hc).2.of_factors <|
        hf.mono fun _ e _ _ h => e h⟩
  exact
    (h.le_of_res (by simpa [Plane.probeMask, Cone.Sector.Probe.res_ask _ _ _ h, h.res_focus]
        using key.infer2) fun K k ha => by
      simpa [Plane.probeMask, Cone.Sector.Probe.res_ask _ _ _ k,
      Cone.Sector.Probe.res_focus_apart.infer2 h k ha] using key.infer2 :
          Plane.probeMask.infer2 ≤ Cone.Sector.Probe.ask.infer3) _ _
      (le_rfl.has_ask.mpr
        ⟨Ultrafilter.Series.World.has_tapSeq.mpr
            ⟨this, (hc.lift_at (ht.map (c.eval x))).congr (r.mono fun _ => funext)⟩,
          hx⟩)
theorem _root_.LE.le.has_mask_pi [Finite p] {X : p → TyOn ι} [∀ j i, Finite <| X j i]
    [∀ j i, AddCommGroup (X j i)] (h : J ≤ I) (x : W.Val fun i => ∀ j, _) :
    W.Has (Plane.probeMask J b : Cone.Sector.Probe L I _) x ↔
      ∀ j, W.Has (Plane.probeMask J b : I.Probe L (X j)) fun i w => x i w j := by
  refine ⟨fun hx j => hx.mask_map h fun _ => Pi.evalAddMonoidHom.infer3, fun hx => ?_⟩
  let := Fintype.ofFinite
  exact
    (by ext
        simp : x = ∑ j, fun i w => Pi.single j <| x i w j) ▸
      Ultrafilter.Series.World.has_sum fun j _ =>
        (hx j).mask_map h fun i => AddMonoidHom.single (X · i) j
end
abbrev _root_.Ultrafilter.probeRequestPack
    (p : ∀ i, Ultrafilter.Series.ProbeRequest (L₁ i) <| X₁ i) :
    Ultrafilter.Series.ProbeRequest (v.seriesPack L₁) fun z => X₁ z.1 z.2 :=
  .mk _ (Ultrafilter.Series.Raw.pack v (p · |>.P)) fun z => (p z.1).f z.2
variable {D v} [Finite.Each D] [Nonempty.Each D] {Γ : Ultrafilter.Series.Ctx (v.seriesPack L₁) D}
  {Δ} {x : ∀ z, D z → X₁ z.1 z.2}
def _root_.Ultrafilter.Series.Ctx.Slices (Γ : Ultrafilter.Series.Ctx (v.seriesPack L₁) D)
    (Δ : ∀ i, Ultrafilter.Series.Ctx _ fun j => D ..) :=
  ∀ᶠ i in v, ∀ j, Γ.A.infer1 = (Δ i).A j ∧ Γ.b (i, j) = (Δ i).b j
section
variable (h : Γ.Slices Δ)
include h
theorem _root_.Ultrafilter.Series.Ctx.Slices.price :
    Γ.price = v.asymptoticPack v₂ (Δ · |>.price) := by
  simp [Ultrafilter.Series.Ctx.price, Ultrafilter.pack_mk]
  exact Ultrafilter.Asymptotic.mk_congr (Beal.eventually_tensor (h.mono (by simp_all)))
theorem _root_.Ultrafilter.Series.Ctx.Slices.charge p (x : ∀ z, D z → X₁ ..) :
    Γ.charge (v.probeRequestPack p) x =
      v.asymptoticPack v₂ fun i => (Δ i).charge (p i) fun j => x _ := by
  have : (v.probeRequestPack p).P.seed.Slices (p · |>.P.seed) := .of_forall (by solve_by_elim)
  simp [Ultrafilter.Series.Ctx.inc, ← Pi.sub_def]
  exact
    congrArg₂.infer1
      (congrArg₂.infer1
        (by apply h.mono
            simp_all : Γ.request (Ultrafilter.probeRequestPack ..) x |>.Slices _).price h.price)
      this.price
end
theorem _root_.Ultrafilter.Series.Ctx.Assigns.slices_exists (hx : Γ.Assigns (fun z => A₂ ..) x) :
    ∃ (b : ∀ z, _) (Δ : _),
        Γ.Free b ∧ (Γ.more b).Slices Δ ∧ ∀ᶠ i in v, (Δ i).Assigns (A₂ i) fun j => x _ := by
  let b z := Cone.PriceModel.bodyTap ((v.seriesPack L₁).lab z) 0 (x z)
  let Δ i :=
    if hs : ∀ᶠ j in v₂, (Γ.b (i, j)).Sep then
      ⟨fun j => Γ.A.infer1, fun j => _ + b.infer1, hs.mono fun _ h => h.add_right.infer1⟩
    else Ultrafilter.Series.ctxBase.infer1 fun j => Γ.A.infer1
  have := Beal.eventually_tensor Γ.sep
  use b, Δ, hx.2, this.mono fun i hi => by simp [Δ, hi]
  filter_upwards [this, hx.1] with i hi hx
  simpa [Δ, hi] using .intro hx <| Ultrafilter.Series.Ctx.at_body <| by simp [b, add_assoc]
variable [∀ i, ∀ j, Finite (X₁ i j)]
section
variable [∀ i, ∀ j, Nonempty (X₁ i j)] (R : ∀ i, Ultrafilter.Series.Read (L₁ i) <| A₂ i)
  {S : ∀ i, Ultrafilter.Series.Read (L₁ i) <| A₂ i} (v)
def _root_.Ultrafilter.readPack : Ultrafilter.Series.Read (v.seriesPack L₁) fun z => A₂ z.1 z.2 :=
  Ultrafilter.Series.ProbeRequest.readMk.infer1 (v.probeRequestPack (R · |>.rep))
variable {p₁ : ∀ i, Ultrafilter.Series.ProbeRequest (L₁ i) <| X₁ i} {q v R}
theorem _root_.Ultrafilter.Series.Read.ub_mk_pack {d} : (∀ᶠ i in v,
        (Ultrafilter.Series.ProbeRequest.readMk.infer1 (p₁ i)).UB
          ((Ultrafilter.Series.ProbeRequest.readMk (A₂ i)) (q i)) (d i)) →
              ((Ultrafilter.Series.ProbeRequest.readMk fun z => A₂ ..) (v.probeRequestPack p₁)).UB
      ((Ultrafilter.Series.ProbeRequest.readMk _) (v.probeRequestPack q))
      (v.asymptoticPack v₂ d) := by
  intro h D _ _ Γ x hx
  let ⟨b, Δ, ⟨hb, hs, hΔ⟩⟩ := hx.slices_exists
  simp [hx.eval_mk, ← hb.charge, hs.charge, ← map_add]
  apply Filter.EventuallyLE.asymptoticPack_mono
  filter_upwards [h, hΔ] with i hi hΔ
  simpa [hΔ.eval_mk] using hi hΔ
theorem _root_.Ultrafilter.Series.Read.ub_pack :
    (∀ᶠ i in v, (R i).UB (S i) (q i)) →
      (v.readPack R).UB (v.readPack S) (v.asymptoticPack v₂ q) :=
  by simp_all [Ultrafilter.readPack, Ultrafilter.Series.Read.ub_mk_pack]
theorem _root_.Ultrafilter.Series.Read.pack_eq_mk R
    {p : ∀ i, Ultrafilter.Series.ProbeRequest (L₁ i) _} : (∀ᶠ i in v, R i
        = Ultrafilter.Series.ProbeRequest.readMk (A₂ i) (p i)) → v.readPack R
        = Ultrafilter.Series.ProbeRequest.readMk.infer1 (v.probeRequestPack p) :=
  fun h => by apply le_antisymm <;>
      rw [Ultrafilter.Series.Read.le_iff_ub_zero, ← map_zero Ultrafilter.asymptoticPack.infer2] <;>
    exact
      Ultrafilter.Series.Read.ub_mk_pack <|
        h.mono <| by simp_all [Ultrafilter.Series.Read.le_iff_ub_zero.symm]
variable (v R S)
theorem _root_.Ultrafilter.Series.Read.cost_pack :
    (v.readPack R).cost = v.asymptoticPack v₂ (R · |>.cost) := by
  rw [Ultrafilter.Series.Read.cost, Ultrafilter.readPack,
    Ultrafilter.Series.Ctx.Assigns.eval_mk Ultrafilter.Series.assigns_base.infer2]
  have :
    (Ultrafilter.Series.ctxBase (v.seriesPack L₁) fun z => A₂ z.1 z.2).Slices fun i =>
      Ultrafilter.Series.ctxBase .. :=
    .of_forall (by solve_by_elim)
  rw [this.charge]
  rfl
theorem _root_.Ultrafilter.Series.Read.pack_sup :
    v.readPack (fun i => R i ⊔ S i) = v.readPack R ⊔ v.readPack S := by
  rw [Ultrafilter.Series.Read.pack_eq_mk (p := fun i => R.infer1.rep.join S.infer1.rep),
    Ultrafilter.readPack, Ultrafilter.readPack, Ultrafilter.Series.Read.mk_join.symm]
  exact .of_forall (by solve_by_elim)
variable {v R S}
theorem _root_.Ultrafilter.Series.Read.realizes_pack {b : ∀ i j, _}
    (h : ∀ᶠ i in v, (R i).Realizes <| b i) : (v.readPack R).Realizes fun z => b .. :=
        fun D _ _ Γ x hx => hx.slices_exists.elim fun c ⟨Δ, ⟨hc, hs, hΔ⟩⟩ => by
      rw [Ultrafilter.readPack, hx.eval_mk, hc.charge.infer2.symm, hc.price_add.infer1.symm,
          hc.price.symm, Ultrafilter.Series.Ctx.more_more.infer3.symm, hs.charge,
        Ultrafilter.Series.Ctx.Slices.price (Δ := fun i =>
            (Δ i).more fun j => b .. |>.comap (x (i, j))) <|
          hs.mono (by simp_all),
        hs.price, map_sub.infer3.symm]
      exact Ultrafilter.Asymptotic.pack_congr ((h.and hΔ).mono fun _ h => h.1 h.2)
theorem _root_.Ultrafilter.Series.Read.interp_pack {Rm t}
    (h : ∀ᶠ i in v, Ultrafilter.Series.Read.Interp t (R i) (S i) <| Rm i) :
    Ultrafilter.Series.Read.Interp t (v.readPack R) (v.readPack S) (v.readPack Rm) := fun ε hε => by
      have pick i :
        ∃ a b c, Nonempty (Ultrafilter.Series.Read.Blend t a b c) ∧ (_ → _ ∧ _ ∧ Rm.infer1.UB c _)
      by_cases k : Ultrafilter.Series.Read.Interp t (R i) (S i) <| Rm i
      exact (k ε hε).elim fun _ ⟨_, ⟨_, h1, h2⟩⟩ =>
        ⟨_, _, _, h1, Function.const _ h2⟩
      exact ⟨_, _, _, t.blend_refl (R i), fun hi => (k hi).elim⟩
      choose a b c hb hq using pick
      refine
        Ultrafilter.Asymptotic.pack_const_const.infer3 ▸
          ⟨v.readPack a, v.readPack b, v.readPack c, ?_, ?_, ?_, ?_⟩
      let k i := (hb i).some
      have auxLemma (p : ∀ i, Ultrafilter.Series.ProbeRequest (L₁ i) <| X₁ i) :
        (Ultrafilter.probeRequestPack ..).P.seed.price =
          v.asymptoticPack v₂ (p · |>.P.seed.price) :=
        Ultrafilter.Series.Ctx.Slices.price (.of_forall (by solve_by_elim))
      let q i := k i |>.p.rebody (k i).v₁
      let m i := k i |>.p.rebody (k i).vm
      refine
        .intro
          <| .mk (Ultrafilter.probeRequestPack ..) _ _ _ _
            (Ultrafilter.Series.Read.pack_eq_mk.infer1 <| .of_forall (k · |>.e₀))
            (Ultrafilter.Series.Read.pack_eq_mk (p := q) _ (k · |>.e₁))
            (Ultrafilter.Series.Read.pack_eq_mk (p := m) _ (k · |>.em))
            (Beal.eventually_tensor |>.mpr (k · |>.slide)) ?_
      rw [auxLemma m, auxLemma.infer1, auxLemma q, map_smul.infer3.symm, map_smul.infer3.symm,
        map_add.infer3.symm]
      exact Ultrafilter.Asymptotic.pack_congr <| .of_forall fun i => (k i).fee
      all_goals exact Ultrafilter.Series.Read.ub_pack <| h.mono (by simp_all)
end
variable {L₂ : κ → v₂.Series} {I₁ J} [∀ i, ∀ j, AddCommGroup (X₁ i j)]
  [∀ i, ∀ j, Finite (Y₁ i j)] [∀ i, ∀ j, AddCommGroup (Y₁ i j)]
  (P Q : ∀ i, (Cone.Sector.Probe (L₂ i)) I₁ <| X₁ i) (v)
def _root_.Ultrafilter.probePack :=
  I₁.probeMk (Ultrafilter.Series.Raw.pack v (P · |>.rep))
theorem _root_.Cone.Sector.Probe.defect_pack_raw I₁
    (P Q : ∀ i, Ultrafilter.Series.Raw (L₂ i) <| X₁ i) :
    (I₁.probeMk (Ultrafilter.Series.Raw.pack v P)).defect
        (I₁.probeMk (Ultrafilter.Series.Raw.pack v Q)) =
      v.asymptoticPack v₂ fun i =>
        (Cone.Sector.probeMk I₁ (P i)).defect (I₁.probeMk (Q i)) := by
  simp [Cone.Sector.Probe.defect_eq_mk, Ultrafilter.pack_mk]
  rfl
theorem _root_.Cone.Sector.Probe.mk_pack I (P : ∀ i, Ultrafilter.Series.Raw (L₂ i) <| X₁ i) :
    I.probeMk (Ultrafilter.Series.Raw.pack v P) =
      v.probePack (Cone.Sector.probeMk I <| P ·) := by
  unfold Ultrafilter.probePack
  apply le_antisymm <;>
      simp [Cone.Sector.Probe.defect_eq_zero.symm, Cone.Sector.Probe.defect_pack_raw] <;>
    exact map_zero.infer1
theorem _root_.Cone.Sector.Probe.defect_pack :
    (v.probePack P).defect (v.probePack Q) =
      v.asymptoticPack v₂ fun i => (P i).defect <| Q i :=
  by simp [Ultrafilter.probePack, Cone.Sector.Probe.defect_pack_raw]
theorem _root_.Cone.Sector.Probe.pack_tap a :
    v.probePack (fun i => (a.probeTap : (Cone.Sector.Probe (L₂ i)) I₁ (X₁ i))) =
      Plane.probeTap a :=
  by simp [Plane.probeTap, Cone.Sector.Probe.tapSeq, ← Cone.Sector.Probe.mk_pack]
theorem _root_.Cone.Sector.Probe.len_pack :
    (v.probePack P).len = v.asymptoticPack v₂ (P · |>.len) := by
  rw [Ultrafilter.probePack, Cone.Sector.Probe.len_mk]
  have he i : _ = (P i).rep.len I₁ := Cone.Sector.Probe.len_def.infer1
  simp [he, Ultrafilter.Series.Raw.len, Ultrafilter.Series.Ctx.price, ← Pi.sub_def,
    Ultrafilter.pack_mk]
theorem _root_.Cone.Sector.Probe.pack_shift a :
    v.probePack fun i => P i |>.shift a = (v.probePack P).shift a := by
  show v.probePack (fun i => Cone.Sector.probeMk ..) = (Cone.Sector.probeMk ..).shiftSeq _
  rw [← Cone.Sector.Probe.mk_pack, Cone.Sector.Probe.mk_shift.infer2.symm]
theorem _root_.Cone.Sector.Probe.pack_ask (R : ∀ i, I₁.Probe _ _) (f : ∀ i j, _ →+ Y₁ i j) :
    (v.probePack fun i => (P i).ask (R i) <| f i) =
      (v.probePack P).ask (v.probePack R) fun z => f .. := by
  show
    v.probePack (fun i => Cone.Sector.probeMk ..) =
      (Cone.Sector.probeMk ..).ask (Cone.Sector.probeMk ..) _
  rw [← Cone.Sector.Probe.mk_pack, ←
    Cone.Sector.Probe.ext fun _ _ => le_rfl.has_mk_ask.trans le_rfl.has_ask.symm]
theorem _root_.Cone.Sector.Probe.pack_res :
    J ≤ I₁ → v.probePack fun i => P i |>.res J = (v.probePack P).res J := by
  intro h
  show v.probePack (fun i => Cone.Sector.probeMk ..) = (Cone.Sector.probeMk ..).res J
  rw [← Cone.Sector.Probe.mk_pack, h.mk_res]
theorem _root_.Cone.Sector.Probe.pack_sup :
    v.probePack (fun i => P i ⊔ Q i) = v.probePack P ⊔ v.probePack Q :=
  Cone.Sector.Probe.pack_ask ..
variable {v P Q ι} {u : Ultrafilter ι} {L : u.Series} {W : L.World} {X Y Z : TyOn ι} {A :
  Cone.Env.Each X} {B : Cone.Env.Each Y} {I f₁}
theorem _root_.Cone.Sector.Probe.pack_mono (h : ∀ᶠ i in v, P i ≤ Q i) :
    v.probePack P ≤ v.probePack Q := by
  rw [Cone.Sector.Probe.defect_eq_zero.symm, Cone.Sector.Probe.defect_pack, ←
    map_zero (Ultrafilter.asymptoticPack ..)]
  exact Ultrafilter.Asymptotic.pack_congr (h.mono fun _ => Cone.Sector.Probe.defect_eq_zero.mpr)
def _root_.Cone.Sector.Probe.pack_congr (h : ∀ᶠ i in v, P i = Q i) :=
  le_antisymm (Cone.Sector.Probe.pack_mono (h.mono fun _ hi => hi.le)) <|
    Cone.Sector.Probe.pack_mono (h.mono fun _ hi => hi.ge)
variable [FiniteFamily X]
section
variable [FiniteGroups Y] {x₁}
def _root_.Cone.Sector.Probe.read (P : Cone.Sector.Probe L I Y) f :=
  Ultrafilter.Series.ProbeRequest.readMk A <| .mk _ P.rep f
theorem _root_.Cone.Sector.Probe.cost_read_id (P : I.Probe L Y) :
    (P.read fun _ => id : Ultrafilter.Series.Read L fun i => Cone.Sector.atom I _).cost =
      P.defect (Plane.probeTap 0) := by
  simpa [Ultrafilter.Series.Read.cost, Cone.Sector.Probe.read,
    Ultrafilter.Series.Ctx.Assigns.eval_mk Ultrafilter.Series.assigns_base.infer2] using!
    (I.defect_mk_tap P.rep 0).symm
variable {f : ∀ i, X i → Y i} (hf : ∀ᶠ i in u, (A i).Typed I (f i)) (P₁ Q₁ : I.Probe L Y)
include hf
theorem _root_.Filter.Eventually.worldSees_read {P : I.Probe L Y} :
    W.Sees (P.read f : L.Read A) x₁ ↔
      W.Assigns A x₁ ∧ W.Has P fun i w => f i <| x₁ i w := by
  rw [Ultrafilter.Series.World.has_iff]
  exact and_congr_right fun hx => (and_iff_right (hx.typed hf)).symm
theorem _root_.Filter.Eventually.read_mk (p : L.Raw Y) :
    (I.probeMk p).read f = Ultrafilter.Series.ProbeRequest.readMk A (.mk _ p f) :=
  Ultrafilter.Series.Read.ext fun _ _ hx => by
    simp [hf.worldSees_read, Ultrafilter.Series.World.has_mk, hx.typed hf]
theorem _root_.Filter.Eventually.probeRead_ub :
    (P₁.read f : Ultrafilter.Series.Read L A).UB (Q₁.read f) <| P₁.defect Q₁ := by
  intro D _ _ Γ x hx
  simp [Cone.Sector.Probe.read, hx.eval_mk]
  exact hx.charge_le_add fun D' _ _ Δ y hy hq => by
    simpa using!
    (P₁.rep.inc_le_port ((hy.1.and hf).mono fun i h => h.2.comp h.1) hq).trans
      Cone.Sector.Probe.defect_mk.infer3.ge
theorem _root_.Filter.Eventually.read_mono {P₁ Q₁ : I.Probe L Y} :
    P₁ ≤ Q₁ → (P₁.read f : L.Read A) ≤ Q₁.read f := by
  exact fun h => by
    grind [Ultrafilter.Series.Read.le_iff_ub_zero, Cone.Sector.Probe.defect_eq_zero.mpr h,
    hf.probeRead_ub]
theorem _root_.Filter.Eventually.read_sup :
    (P₁ ⊔ Q₁ |>.read f : L.Read A) = P₁.read f ⊔ Q₁.read f :=
  Ultrafilter.Series.Read.ext fun _ _ hx => by simp [hf.worldSees_read, hx]
theorem _root_.Filter.Eventually.probeRead_tap a :
    ((Plane.probeTap a : Cone.Sector.Probe L I Y).read f : L.Read A) = a.readTap f :=
  Ultrafilter.Series.Read.ext fun _ _ hx => by
    simp [hf.worldSees_read, Ultrafilter.Series.World.sees_tap, Ultrafilter.Series.World.has_tap,
      hx.typed hf]
theorem _root_.Filter.Eventually.read_congr {g} (h : ∀ᶠ i in u, f i = g i)
    (P : I.Probe ..) : (P.read f : L.Read A) = P.read g :=
        Ultrafilter.Series.Read.ext fun _ _ hx => by
    simp [hf.worldSees_read,
      Filter.Eventually.worldSees_read <| by filter_upwards [hf, h] with i hi ki using ki ▸ hi, hx]
    constructor <;> exact fun k => k.congr <| h.mono (by simp_all)
theorem _root_.Filter.Eventually.probeRead_ub_bot :
    (P₁.read f : L.Read A).UB ⊥ (P₁.defect (Plane.probeTap 0)) := by
  simpa [hf.probeRead_tap] using hf.probeRead_ub P₁ (Plane.probeTap 0)
end
section
variable [Finite.Each Y]
theorem _root_.Filter.Eventually.interp_read_shift [AddCommGroup.Each Y]
    (hf : ∀ᶠ i in u, (A i).Typed I <| f₁ i) (P : I.Probe L Y) :
    J = (1 - b) • a + b • p →
      Ultrafilter.Series.Read.Interp b ((P.shift a).read f₁ : L.Read A)
        ((P.shift p).read f₁) ((P.shift J).read f₁) := fun h => by
          simp [Cone.Sector.Probe.shift, Cone.Sector.Probe.shiftSeq, hf.read_mk]
          refine Ultrafilter.Series.Read.Blend.interp <| .mk _ _ _ _ _ rfl rfl rfl ?_ ?_
          subst J
          exact .of_forall fun i => (Cone.PriceModel.Body.Slide.refl (P.rep.b i)).shift _ _
          simp [Ultrafilter.Series.Raw.seed_shift, Ultrafilter.Series.Ctx.price_shift, h,
            Cone.Costs.drift_mix, Ultrafilter.Asymptotic.mk_add,
                Ultrafilter.Asymptotic.mk_const_mul]
          grind [ProbeCalculus.mix_eq]
variable [Nonempty.Each Y] {f : ∀ i, Y i → X i} (hf : ∀ᶠ i in u, (B i).Local (A i) (f i))
include hf
theorem _root_.Ultrafilter.Series.Read.comap_read [FiniteGroups Z] {g}
    (hg : ∀ᶠ i in u, (A i).Typed I <| g i) (P : I.Probe L Z) :
    ((P.read g : Ultrafilter.Series.Read L A).comap f : L.Read B) =
      P.read fun i y => g i <| f i y :=
  Ultrafilter.Series.Read.ext fun _ _ hx => by
    simp [hf.sees_comap, hg.worldSees_read,
      Filter.Eventually.worldSees_read
          ((hg.and hf).mono fun _ h => h.1.comp h.2 : ∀ᶠ i in u, (B i).Typed I fun y => g.infer2),
      hx.map hf]
end
variable {L₃ : ι → Ultrafilter.Series v} {X₂ Y₂ : ι → TyOn κ} {A₁ : ∀ i, ∀ j, Cone.Env (X₂ i j)}
  [∀ i, ∀ j, Finite (X₂ i j)] [∀ i, ∀ j, Nonempty (X₂ i j)]
theorem _root_.Ultrafilter.Series.Read.pack_read [∀ i j, Finite <| Y₂ i j]
    [∀ i j, AddCommGroup <| Y₂ i j] (P : ∀ i, Cone.Sector.Probe _ I _)
    {f : ∀ i j, _ → Y₂ i j} (hf : ∀ᶠ i in u, ∀ᶠ j in v, A₁ .. |>.Typed I (f i j)) :
    u.readPack (fun i => ((P i).read (f i) : (Ultrafilter.Series.Read (L₃ i)) (A₁ i))) =
      (u.probePack P).read fun z => f z.1 z.2 := by
  rw [Ultrafilter.probePack, hf.read_mk.infer1]
  exact Ultrafilter.Series.Read.pack_eq_mk (p := fun i => .mk ..) _ (.of_forall fun _ => rfl)
