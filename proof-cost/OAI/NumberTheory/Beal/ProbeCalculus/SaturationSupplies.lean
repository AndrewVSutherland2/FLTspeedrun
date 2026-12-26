module -- Revised for ShortFLT9, adapted from OpenAI.
public import OAI.NumberTheory.Beal.ProbeCalculus.SaturationWorld

@[expose] public noncomputable section
namespace OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Cone Filter
open scoped Classical

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)}
variable {C : ι → Type} [∀ i, Finite (C i)] [∀ i, Nonempty (C i)]
variable {I J K : Sector}
variable {W : World L} {a b : Plane} {s t : ι → Plane}
variable {x x' : W.Val X} {y : W.Val Y}
open Saturation

namespace World

theorem adm_const (W : World L) (f : ∀ i, X i) : W.Adm (fun i _ => f i) :=
  .of_forall fun _ => .of_forall fun _ _ => rfl

theorem Adm.of_factors (hx : W.Adm x) (h : ∀ᶠ i in u, ∀ w v, x i w = x i v → y i w = y i v) :
    W.Adm y := hx.mono fun _ hc => (hc.and h).mono fun _ h ω => h.2 _ _ (h.1 ω)

theorem Adm.congr (hx : W.Adm x) (h : ∀ᶠ i in u, x i = x' i) : W.Adm x' :=
  hx.of_factors (h.mono fun i hi => by rw [hi]; simp)

theorem Adm.map (hx : W.Adm x) (f : ∀ i, X i → Y i) : W.Adm (fun i w => f i (x i w)) :=
  hx.of_factors (.of_forall fun i _ _ => congrArg (f i))

theorem Adm.pair (hx : W.Adm x) (hy : W.Adm y) : W.Adm (fun i w => (x i w, y i w)) :=
  (hx.and hy).mono fun _ hc => (hc.1.and hc.2).mono fun _ h ω => Prod.ext (h.1 ω) (h.2 ω)

theorem adm_pi {κ : Type} [Finite κ] {X : κ → ι → Type} {x : W.Val (fun i => ∀ j, X j i)} :
    W.Adm x ↔ ∀ j, W.Adm (fun i w => x i w j) :=
  ⟨fun h j => h.map fun _ x => x j,
   fun h => (eventually_all.mpr h).mono fun _ hc =>
    (eventually_all.mpr hc).mono fun _ h ω => funext fun j => h j ω⟩

theorem Local.map (hx : W.Local A x) {f : ∀ i, X i → Y i}
    (hf : ∀ᶠ i in u, (A i).Local (B i) (f i)) : W.Local B (fun i w => f i (x i w)) :=
  ⟨hx.1.map _, hx.2.mono fun _ hc => (hc.and hf).mono fun _ hi => hi.2.comp hi.1⟩

theorem local_prod {z : W.Val (fun i => X i × Y i)} :
    W.Local (fun i => (A i).prod (B i)) z ↔
      W.Local A (fun i w => (z i w).1) ∧ W.Local B (fun i w => (z i w).2) := by
  constructor
  · exact fun h => ⟨h.map (.of_forall fun _ => Env.local_fst),
                     h.map (.of_forall fun _ => Env.local_snd)⟩
  · rintro ⟨⟨hx,hx'⟩,⟨hy,hy'⟩⟩
    exact ⟨hx.pair hy, (hx'.and hy').mono fun _ hc =>
      (hc.1.and hc.2).mono fun _ h _ _ _ r => ⟨h.1 r,h.2 r⟩⟩

theorem local_pi {κ : Type} [Finite κ] {X : κ → ι → Type}
    {A : ∀ j i, Env (X j i)} {x : W.Val (fun i => ∀ j, X j i)} :
    W.Local (fun i => Env.pi (fun j => A j i)) x ↔
      ∀ j, W.Local (A j) (fun i w => x i w j) := by
  refine ⟨fun h j => h.map (.of_forall fun _ _ _ _ r => r j), fun h => ?_⟩
  exact ⟨adm_pi.mpr fun j => (h j).1,
    (eventually_all.mpr fun j => (h j).2).mono fun _ hc =>
      (eventually_all.mpr hc).mono fun _ hi _ _ _ r j => hi j r⟩

theorem local_atom : W.Local (fun i => Env.atom I (X i)) x ↔ W.Typed I x := by
  simp [Local, Typed, Known, Ctx.Local, Ctx.Typed]

theorem Typed.mono (hx : W.Typed I x) (h : I ≤ J) : W.Typed J x :=
  ⟨hx.1, hx.2.mono fun _ hc => hc.mono fun _ hi => hi.mono h⟩

theorem typed_const (W : World L) (I : Sector) (f : ∀ i, X i) : W.Typed I (fun i _ => f i) :=
  local_atom.mp ⟨adm_const .., .of_forall fun _ => Ctx.local_const ..⟩

variable {k : Sector ⊕ (ι → Plane)}

theorem Known.of_factors (hx : W.Known k x) (h : ∀ᶠ i in u, ∀ w v, x i w = x i v → y i w = y i v) :
    W.Known k y := by
  refine ⟨hx.1.of_factors h, hx.2.mono fun _ hc => ?_⟩
  cases k
  · exact (hc.and h).mono fun _ hi _ _ r => hi.2 _ _ (hi.1 r)
  · exact Ctx.At.of_factors hc (h.mono fun _ hi _ _ => hi _ _)

theorem Known.congr (hx : W.Known k x) (h : ∀ᶠ i in u, x i = x' i) : W.Known k x' :=
  hx.of_factors (h.mono fun i hi => by rw [hi]; simp)

theorem Known.map (hx : W.Known k x) (f : ∀ i, X i → Y i) : W.Known k (fun i w => f i (x i w)) :=
  hx.of_factors (.of_forall fun i _ _ => congrArg (f i))

theorem Known.pair (hx : W.Known k x) (hy : W.Known k y) :
    W.Known k (fun i w => (x i w, y i w)) := by
  refine ⟨hx.1.pair hy.1, (hx.2.and hy.2).mono fun _ hc => ?_⟩
  cases k
  · exact (hc.1.and hc.2).mono fun _ h _ _ r => Prod.ext (h.1 r) (h.2 r)
  · exact Ctx.At.pair hc.1 hc.2

theorem Known.map₂ (hx : W.Known k x) (hy : W.Known k y) (f : ∀ i, X i → Y i → Z i) :
    W.Known k (fun i w => f i (x i w) (y i w)) := (hx.pair hy).map fun i z => f i z.1 z.2

theorem known_pi {κ : Type} [Finite κ] {X : κ → ι → Type} {x : W.Val (fun i => ∀ j, X j i)} :
    W.Known k x ↔ ∀ j, W.Known k (fun i w => x i w j) := by
  refine ⟨fun h j => h.map fun _ x => x j, fun h => ?_⟩
  refine ⟨adm_pi.mpr fun j => (h j).1, (eventually_all.mpr fun j => (h j).2).mono fun _ hc => ?_⟩
  cases k
  · exact (eventually_all.mpr hc).mono fun _ hi _ _ r => funext fun j => hi j r
  · exact Ctx.at_pi.mpr hc

theorem typed_pi {κ : Type} [Finite κ] {X : κ → ι → Type} {x : W.Val (fun i => ∀ j, X j i)} :
    W.Typed I x ↔ ∀ j, W.Typed I (fun i w => x i w j) := known_pi

theorem Known.neg [∀ i, Neg (X i)] (hx : W.Known k x) : W.Known k (-x) := hx.map fun _ a => -a

theorem Known.add [∀ i, Add (X i)] (hx : W.Known k x) (hx' : W.Known k x') : W.Known k (x + x') :=
  hx.map₂ hx' fun _ a b => a + b

theorem Known.sub [∀ i, Sub (X i)] (hx : W.Known k x) (hx' : W.Known k x') : W.Known k (x - x') :=
  hx.map₂ hx' fun _ a b => a - b

theorem Known.mul [∀ i, Mul (X i)] (hx : W.Known k x) (hx' : W.Known k x') : W.Known k (x * x') :=
  hx.map₂ hx' fun _ a b => a * b

theorem shiftSeq_local : (W.shiftSeq s).Local A x ↔ W.Local A x := Iff.rfl

@[simp] theorem shiftSeq_zero (W : World L) : W.shiftSeq 0 = W := by simp [shiftSeq]
@[simp] theorem shift_zero (W : World L) : W.shift 0 = W := W.shiftSeq_zero

theorem shiftSeq_shiftSeq (W : World L) (s t : ι → Plane) :
    (W.shiftSeq s).shiftSeq t = W.shiftSeq (s+t) := by simp [shiftSeq, add_assoc]

theorem shift_shift (W : World L) (a b : Plane) :
    (W.shift a).shift b = W.shift (a+b) := shiftSeq_shiftSeq _ _ _

@[simp] theorem shiftSeq_typed : (W.shiftSeq s).Typed I x ↔ W.Typed I x := Iff.rfl
@[simp] theorem shift_typed : (W.shift a).Typed I x ↔ W.Typed I x := Iff.rfl

/-! ### Transport between charts -/

theorem assigns_iff : W.Assigns A x ↔ W.Local A x ∧ W.At 0 x := by
  simp only [Assigns, Local, At, AtSeq, Known, Sum.elim_inr, Ctx.Assigns]
  rw [eventually_and, ← and_and_left]; rfl

section
variable {c d : Chart L}

/-- For comparable charts, a supply-reflecting context map. -/
structure Transition (c d : Chart L) where
  f : ∀ i, d.C i → c.C i
  map : ∀ i ω, f i (d.proj.map i ω) = c.proj.map i ω
  ext : c.ctx.Ext d.ctx f
  supplies {X : ι → Type} [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
    (P : Raw L X) (x : ∀ i, c.C i → X i) :
    d.ctx.Supplies P (fun i t => x i (f i t)) ↔ c.ctx.Supplies P x

theorem transition (h : c ≤ d) : Nonempty (Transition c d) := by
  change Relation.ReflTransGen Step c d at h
  induction h with
  | refl => exact ⟨fun _ => id, fun _ _ => rfl, Ctx.ext_refl _, fun _ _ => Iff.rfl⟩
  | @tail d e _ h ih =>
    obtain ⟨g⟩ := ih
    have : Nonempty (Transition d e) := by
      rcases h with h | f
      · exact ⟨_, h.map, h.ctx.ext, fun _ _ => h.ctx.supplies⟩
      · exact ⟨fun _ => Prod.fst, fun _ _ => rfl, Ctx.att_ext .., fun _ _ => f.supplies.att⟩
    obtain ⟨k⟩ := this
    refine ⟨fun i t => g.f i (k.f i t), fun i ω => ?_, g.ext.trans k.ext, ?_⟩
    · rw [k.map, g.map]
    · intro _ _ _ P x
      exact (k.supplies P (fun i t => x i (g.f i t))).trans (g.supplies P x)

theorem Transition.eval_lift (g : Transition c d) (x : ∀ i, c.C i → X i) :
    d.eval (c.lift x) = fun i t => x i (g.f i t) := by
  funext i t
  rw [Chart.eval, Chart.lift, ← g.map, Chart.map_sectionMap]

theorem lift_adm (hc : W.root ≤ c) (x : ∀ i, c.C i → X i) : W.Adm (c.lift x) := by
  refine (eventually_ge hc).mono fun d hd => ?_
  obtain ⟨g⟩ := transition hd
  rw [Chart.Recovers, g.eval_lift]
  exact .of_forall fun i ω => congrArg _ (g.map i ω)

variable {x : ∀ i, c.C i → X i}

theorem lift_local (hc : W.root ≤ c) (h : (W.ctx c).Local A x) : W.Local A (c.lift x) := by
  refine ⟨lift_adm hc _, (eventually_ge hc).mono fun d hd => ?_⟩
  obtain ⟨g⟩ := transition hd
  rw [g.eval_lift]
  exact h.ext (g.ext.shift _)

theorem lift_at (hc : W.root ≤ c) (h : (W.ctx c).At s x) : W.AtSeq s (c.lift x) := by
  refine ⟨lift_adm hc _, (eventually_ge hc).mono fun d hd => ?_⟩
  obtain ⟨g⟩ := transition hd
  rw [g.eval_lift]
  exact h.ext (g.ext.shift _)

section
variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)] {P : Raw L X}

theorem ctx_supplies : (W.ctx c).Supplies P x ↔ c.ctx.Supplies (P.shift (-W.offset)) x := by
  rw [← Ctx.supplies_shift (s := -W.offset), ctx, Ctx.shift_shift, add_neg_cancel, Ctx.shift_zero]

theorem lift_supplies (hc : W.root ≤ c) : W.Supplies P (c.lift x) ↔ (W.ctx c).Supplies P x := by
  rw [Supplies, and_iff_right (lift_adm hc x)]
  refine Iff.trans ?_ (eventually_const (f := W.charts))
  apply eventually_congr
  refine (eventually_ge hc).mono fun d hd => ?_
  obtain ⟨g⟩ := transition hd
  rw [g.eval_lift, ctx_supplies, ctx_supplies, g.supplies]

end

theorem ctx_ofCtx (Γ : Ctx L C) : (ofCtx Γ).ctx (ofCtx Γ).root = Γ := Γ.shift_zero

variable {Γ : Ctx L C} {x : ∀ i, C i → X i}

theorem generic_typed (h : Γ.Typed I x) : (ofCtx Γ).Typed I (fun i ω => x i (generic Γ i ω)) :=
  local_atom.mp (lift_local (W := ofCtx Γ) (x := x) le_rfl (by
    rw [ctx_ofCtx]
    exact h.mono fun _ hi => Env.local_atom.mpr hi))

theorem generic_assigns (h : Γ.Assigns A x) :
    (ofCtx Γ).Assigns A (fun i ω => x i (generic Γ i ω)) :=
  assigns_iff.mpr
    ⟨lift_local (W := ofCtx Γ) (x := x) le_rfl (by rw [ctx_ofCtx]; exact h.1),
      lift_at (W := ofCtx Γ) (x := x) le_rfl (by rw [ctx_ofCtx]; exact h.2)⟩

theorem generic_supplies [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)] {P : Raw L X} :
    (ofCtx Γ).Supplies P (fun i ω => x i (generic Γ i ω)) ↔ Γ.Supplies P x := by
  exact (lift_supplies (W := ofCtx Γ) (x := x) le_rfl).trans (by rw [ctx_ofCtx])

end

/-! ### Assignments and temperature -/

theorem shiftSeq_ctx (W : World L) (s : ι → Plane) (c : Chart L) :
    (W.shiftSeq s).ctx c = (W.ctx c).shift s := (Ctx.shift_shift ..).symm

theorem at_const (W : World L) (a : Plane) (f : ∀ i, X i) : W.At a (fun i _ => f i) :=
  ⟨adm_const .., .of_forall fun _ => Ctx.at_const ..⟩

theorem Assigns.zero (hx : W.Assigns A x) : W.At 0 x := (assigns_iff.mp hx).2

theorem Assigns.loc (hx : W.Assigns A x) : W.Local A x := (assigns_iff.mp hx).1

theorem Assigns.typed (hx : W.Assigns A x) {f : ∀ i, X i → Y i}
    (hf : ∀ᶠ i in u, (A i).Typed I (f i)) : W.Typed I (fun i w => f i (x i w)) :=
  local_atom.mp (hx.loc.map (hf.mono fun _ => Env.local_atom.mpr))

theorem assigns_atom : W.Assigns (fun i => Env.atom I (X i)) x ↔ W.Typed I x ∧ W.At 0 x := by
  rw [assigns_iff, local_atom]

theorem At.cool (hx : W.At a x) (h : ∀ r, temp r b ≤ temp r a) : W.At b x :=
  ⟨hx.1, hx.2.mono fun _ hc => hc.cool (.of_forall fun _ => h)⟩

theorem AtSeq.cool_on (hx : W.AtSeq s x) (hi : W.Typed I x)
    (h : ∀ᶠ i in u, ∀ r ∈ I, temp r (t i) ≤ temp r (s i)) : W.AtSeq t x :=
  ⟨hx.1, (hx.2.and hi.2).mono fun _ hc => hc.1.cool_on hc.2 h⟩

theorem At.cool_on (hx : W.At a x) (hi : W.Typed I x) (h : ∀ r ∈ I, temp r b ≤ temp r a) :
    W.At b x := AtSeq.cool_on hx hi (.of_forall fun _ => h)

theorem at_pi {κ : Type} [Finite κ] {X : κ → ι → Type} {x : W.Val (fun i => ∀ j, X j i)} :
    W.At a x ↔ ∀ j, W.At a (fun i w => x i w j) := known_pi

theorem Assigns.map (hx : W.Assigns A x) {f : ∀ i, X i → Y i}
    (hf : ∀ᶠ i in u, (A i).Local (B i) (f i)) : W.Assigns B (fun i w => f i (x i w)) :=
  assigns_iff.mpr ⟨hx.loc.map hf,hx.zero.map _⟩

theorem assigns_prod {z : W.Val (fun i => X i × Y i)} :
    W.Assigns (fun i => (A i).prod (B i)) z ↔
      W.Assigns A (fun i w => (z i w).1) ∧ W.Assigns B (fun i w => (z i w).2) := by
  constructor
  · exact fun h => ⟨h.map (.of_forall fun _ => Env.local_fst),
                     h.map (.of_forall fun _ => Env.local_snd)⟩
  · exact fun ⟨hx,hy⟩ => assigns_iff.mpr ⟨local_prod.mpr ⟨hx.loc, hy.loc⟩, hx.zero.pair hy.zero⟩

theorem assigns_pi {κ : Type} [Finite κ] {X : κ → ι → Type}
    {A : ∀ j i, Env (X j i)} {x : W.Val (fun i => ∀ j, X j i)} :
    W.Assigns (fun i => Env.pi (fun j => A j i)) x ↔
      ∀ j, W.Assigns (A j) (fun i w => x i w j) := by
  simp_rw [assigns_iff]
  rw [local_pi, at_pi, forall_and]

theorem shiftSeq_atSeq : (W.shiftSeq t).AtSeq s x ↔ W.AtSeq (s-t) x := by
  simp only [AtSeq, Known, Sum.elim_inr]
  simp_rw [shiftSeq_ctx, Ctx.at_shift]
  rfl

theorem shift_at : (W.shift b).At a x ↔ W.At (a-b) x := shiftSeq_atSeq

theorem assigns_shift : (W.shiftSeq s).Assigns A x ↔ W.Local A x ∧ W.AtSeq (-s) x := by
  rw [assigns_iff, shiftSeq_local]
  change (_ ∧ (W.shiftSeq s).AtSeq 0 x) ↔ _
  rw [shiftSeq_atSeq, zero_sub]

theorem Typed.finite (h : W.Typed I x) : ∀ᶠ i in u, (Set.range (x i)).Finite := by
  obtain ⟨c,hc⟩ := h.1.exists
  refine hc.mono fun i hi => (Set.finite_range (c.eval x i)).subset ?_
  rintro _ ⟨ω,rfl⟩
  exact ⟨_,hi ω⟩

theorem Adm.exists_at (h : W.Adm x) : ∃ t : ι → ℝ, W.AtSeq (fun i => up (t i)) x := by
  obtain ⟨c,hc,r⟩ := (W.eventually_root_le.and h).exists
  obtain ⟨t,ht⟩ := (W.ctx c).exists_at
  exact ⟨t, (lift_at hc (ht.map (c.eval x))).congr (r.mono fun _ hi => funext hi)⟩

/-! ### Supply and witnesses -/

section
variable {b b' : ∀ i, Body (L.lab i) (X i)}

theorem free_comap {f : ∀ i, Y i → X i} :
    W.Free (fun i => (b i).comap (f i)) y ↔
      W.Adm y ∧ W.Free b (fun i w => f i (y i w)) := by
  simp only [Free, Body.comap_comap, Function.comp_def]
  exact ⟨fun h => ⟨h.1, h.1.map f, h.2⟩, fun h => ⟨h.1,h.2.2⟩⟩

theorem free_sum {κ : Type} [Fintype κ] {b : κ → ∀ i, Body (L.lab i) (X i)} :
    W.Free (fun i => ∑ j, b j i) x ↔ W.Adm x ∧ ∀ j, W.Free (b j) x := by
  simp only [Free, Body.comap_sum, Ctx.free_sum, Finset.mem_univ, forall_true_left, eventually_all]
  exact ⟨fun h => ⟨h.1, fun j => ⟨h.1,h.2 j⟩⟩, fun h => ⟨h.1, fun j => (h.2 j).2⟩⟩

end

variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]
variable {P : Raw L X} {Q : Raw L Y}

theorem Supplies.congr (h : W.Supplies P x) (he : ∀ᶠ i in u, x i = x' i) : W.Supplies P x' :=
  ⟨h.1.congr he, h.2.mono fun _ hc => hc.congr (he.mono fun i hi => by
    unfold Chart.eval; rw [hi])⟩

theorem supplies_const (W : World L) (P : Raw L X) (x : ∀ i, X i) : W.Supplies P (fun i _ => x i) :=
  ⟨adm_const .., .of_forall fun _ => Ctx.supplies_const ..⟩

theorem Supplies.neg (h : W.Supplies P x) : W.Supplies P (-x) :=
  ⟨h.1.map (fun _ => (-·)), h.2.mono fun _ hc => hc.neg⟩

theorem Supplies.add (h : W.Supplies P x) (h' : W.Supplies P x') : W.Supplies P (x+x') :=
  ⟨(h.1.pair h'.1).map (fun _ z => z.1 + z.2),
    (h.2.and h'.2).mono fun _ hc => hc.1.add hc.2⟩

theorem supplies_shift : (W.shiftSeq s).Supplies (P.shift s) x ↔ W.Supplies P x := by
  unfold Supplies
  simp_rw [shiftSeq_ctx, Ctx.supplies_shift]
  rfl

theorem supplies_tap : W.Supplies (Raw.tap s) x ↔ W.AtSeq s x := by
  simp [Supplies, AtSeq, Known, Ctx.supplies_tap]

theorem supplies_prod :
    W.Supplies (P.prod Q) (fun i w => (x i w, y i w)) ↔
      W.Supplies P x ∧ W.Supplies Q y := by
  unfold Supplies
  rw [and_and_and_comm, ← eventually_and]
  exact and_congr
    ⟨fun h => ⟨h.map (fun _ => Prod.fst), h.map (fun _ => Prod.snd)⟩, fun h => h.1.pair h.2⟩
    (eventually_congr (.of_forall fun _ => Ctx.supplies_prod))

theorem Supplies.eval (h : W.Supplies P x) {c : Chart L} (hc : W.root ≤ c)
    (r : c.Recovers x) : (W.ctx c).Supplies P (c.eval x) :=
  (lift_supplies hc).mp (h.congr (r.mono fun _ hi => (funext hi).symm))

/-- Saturation: supply is equivalent to occurrence, with an actual seed value as witness. -/
theorem supplies_iff :
    W.Supplies P x ↔ ∃ y : W.Val P.Y, W.Local P.B y ∧
      W.Free P.b (fun i w => (x i w, y i w)) := by
  constructor
  · intro h
    obtain ⟨c,hc,r⟩ := (W.eventually_root_le.and h.1).exists
    -- Attach in the original coordinate frame.
    let P' := P.shift (-W.offset)
    obtain ⟨p,hp,hmap⟩ := exists_att (c := c) P' _ (ctx_supplies.mp (h.eval hc r))
    let d : Chart L := ⟨_, c.ctx.att P' (c.eval x), p⟩
    have hd : W.root ≤ d := hc.trans hp
    let x' : ∀ i, d.C i → X i := fun i t => c.eval x i t.1
    have e : ∀ᶠ i in u, d.lift x' i = x i :=
      r.mono fun _ hi => funext fun ω => (congrArg _ (hmap _ ω)).trans (hi ω)
    have hocc : (W.ctx d).Occurs P x' := by
      rw [← Ctx.occurs_shift (s := -W.offset), ctx, Ctx.shift_shift, add_neg_cancel, Ctx.shift_zero]
      exact c.ctx.occurs_att ..
    obtain ⟨y,hy,hf⟩ := hocc
    refine ⟨d.lift y, lift_local hd hy, h.1.pair (lift_adm hd y),
      (eventually_ge hd).mono fun z hz => ?_⟩
    obtain ⟨g⟩ := transition hz
    refine (hf.ext (g.ext.shift W.offset)).congr ?_
    filter_upwards [e] with i hi
    simp only [Body.comap_comap, Function.comp_def]
    apply congrArg (P.b i).comap
    funext t
    simp only [Chart.eval, ← hi, Chart.lift, ← g.map, Chart.map_sectionMap]
  · rintro ⟨y,hy,hf⟩
    exact ⟨hf.1.map (fun _ => Prod.fst), (hy.2.and hf.2).mono fun _ hc =>
      Ctx.Occurs.supplies ⟨_,hc.1,hc.2⟩⟩

theorem supplies_pi {κ : Type} [Fintype κ] {X : κ → ι → Type}
    [∀ j i, Finite (X j i)] [∀ j i, AddCommGroup (X j i)]
    {P : ∀ j, Raw L (X j)} {x : W.Val (fun i => ∀ j, X j i)} :
    W.Supplies (Raw.pi P) x ↔ ∀ j, W.Supplies (P j) (fun i w => x i w j) := by
  simp_rw [supplies_iff]
  constructor
  · exact fun ⟨y, hy, hf⟩ j => ⟨_, local_pi.mp hy j, (free_comap.mp ((free_sum.mp hf).2 j)).2⟩
  · intro h
    choose y hy hf using h
    have had := (adm_pi (x := x)).mpr fun j => (hf j).1.map fun _ => Prod.fst
    have hloc : W.Local (Raw.pi P).B (fun i w j => y j i w) := local_pi.mpr hy
    exact ⟨_, hloc, free_sum.mpr ⟨had.pair hloc.1, fun j =>
      free_comap.mpr ⟨had.pair hloc.1, hf j⟩⟩⟩

end World

end OAI.NumberTheory.Beal.ProbeCalculus
