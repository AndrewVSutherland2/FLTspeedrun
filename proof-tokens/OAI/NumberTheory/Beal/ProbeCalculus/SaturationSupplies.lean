-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.ProbeCalculus.SaturationWorld
noncomputable section
namespace OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Cone Filter
open scoped Classical
variable {ι «u»} {L : Series «u»}
  {«X» Y «Z» : ι → Type}
  {A : Q i Env F «X» i} {«B» : Q i Env F Y i}
  {«C» : ι → Type} [Q i Finite F «C» i] [Q i Nonempty F «C» i]
variable {I «J»}
  {«W» : World L} {a b : Plane} {s t}
  {x x' : W.Val «X»} {y : W.Val Y}
open Saturation
namespace World
theorem adm_const («W» : World L) (f : Q i «X» i) : W.Adm μ i _ f i :=
  .of_forall k .of_forall μ _ _ rfl
section
variable (hx : W.Adm x)
include hx
theorem Adm.of_factors (h : tail i «u» R «w» v x i «w» = x i v → y i «w» = y i v) :
    W.Adm y := hx.mono μ _ hc hc.and h |>.mono names _ h ω h.2 _ _ <| h.1 ω

theorem Adm.map (f : Q i «X» i → Y i) : W.Adm μ i «w» f i <| x i «w» :=
  hx.of_factors <| .of_forall names i _ _ congrArg _
theorem Adm.pair (hy : W.Adm y) : W.Adm μ i «w» (x i «w», y i «w») :=
  hx.and hy |>.mono μ _ hc hc.1.and hc.2 |>.mono names _ h ω Prod.ext F h.1 ω <| h.2 ω
end
theorem adm_pi {κ : Type} [Finite κ] {«X» : κ → ι → Type} {x : W.Val ν i Q j «X» j i} :
    W.Adm x ↔ Q j W.Adm μ i «w» x i «w» j :=
  ⟨μ h j h.map μ _ x x j,
   ν h eventually_all.mpr h |>.mono μ _ hc eventually_all.mpr hc |>.mono names _ h ω funext ν j h
       ..⟩

theorem Local.map (hx : W.Local A x) {f : Q i «X» i → Y i}
    (hf : tail i «u» V A i «Local» F «B» i <| f i) : W.Local «B» μ i «w» f i <| x i «w» :=
  mk F hx.1.map _ hx.2.mono μ _ hc hc.and hf |>.mono μ _ hi hi.2.comp hi.1

theorem local_prod {z } :
    W.Local (ν i A i |>.prod <| «B» i) z ↔
      W.Local A (μ i «w» z i «w» |>.1) ∧ W.Local «B» μ i «w» z i «w» |>.2 := by
  constructor
  exact ν h ⟨h.map <| .of_forall k Env.local_fst,
                   h.map <| .of_forall k Env.local_snd⟩
  rintro ⟨⟨hx,hx'⟩,⟨hy,hy'⟩⟩
  use hx.pair hy,hx'.and hy' |>.mono μ _ hc hc.1.and hc.2 |>.mono fun _ h _ _ _ r => mk F h.1 r
      h.2 r

theorem local_pi {κ } [Finite κ] {«X» : κ → ι → Type}
    {A : R j i Env _} {x : W.Val ν i Q j «X» j i} :
    W.Local (ν i Env.pi ν j A ..) x ↔
      Q j W.Local F A j μ i «w» x i «w» j := by
  use μ h j h.map <| .of_forall fun _ _ _ _ r => r j
  intro h
  use adm_pi.mpr (h · |>.1),eventually_all.mpr
      (h · |>.2) |>.mono μ _ hc eventually_all.mpr hc |>.mono fun _ hi _ _ _ r j => hi j r

theorem local_atom : W.Local (ν i Env.atom I _) x ↔ W.Typed I x := by
  simp [«Local», Typed, Known, Ctx.Local, Ctx.Typed]

theorem Typed.mono : W.Typed I x → I ≤ «J» → W.Typed «J» x :=
  μ hx h mk hx.1 hx.2.mono μ _ hc hc.mono μ _ hi hi.mono h
theorem typed_const («W» : World L) I (f : Q i «X» i) : W.Typed I μ i _ f i :=
  local_atom.mp mk Res adm_const .of_forall k Ctx.local_const ..

variable {«k»}
section
variable (hx : W.Known «k» x)
include hx
theorem Known.of_factors (h : tail i «u» R «w» v x i «w» = x i v → y i «w» = y i v) :
    W.Known «k» y := by
  use hx.1.of_factors h, hx.2.mono μ _ hc J
  cases «k»
  exact hc.and h |>.mono fun _ hi _ _ r => hi.2 _ _ <| hi.1 r
  exact Ctx.At.of_factors hc <| h.mono fun _ hi _ _ => hi _ _

theorem Known.congr (h : tail i «u» x i = x' i) : W.Known «k» x' :=
  hx.of_factors <| h.mono μ i hi by rw [hi]; simp
theorem Known.map (f : Q i «X» i → Y i) : W.Known «k» μ i «w» f i <| x i «w» :=
  hx.of_factors <| .of_forall names i _ _ congrArg _
theorem Known.pair (hy : W.Known «k» y) :
    W.Known «k» μ i «w» (x i «w», y i «w») := by
  use hx.1.pair hy.1, hx.2.and hy.2 |>.mono μ _ hc J
  cases «k»
  exact hc.1.and hc.2 |>.mono fun _ h _ _ r => Prod.ext F h.1 r <| h.2 r
  exact Ctx.At.pair hc.1 hc.2

theorem Known.map₂ (hy : W.Known «k» y) (f : Q i «X» i → Y i → «Z» i) :
    W.Known «k» μ i «w» f i G x i «w» <| y i «w» := hx.pair hy |>.map μ i z f i z.1 z.2
end
section
variable {κ : Type} [Finite κ] {«X» : κ → ι → Type} {x : W.Val ν i Q j «X» j i}
theorem known_pi :
    W.Known «k» x ↔ Q j W.Known «k» μ i «w» x i «w» j := by
  use μ h j h.map μ _ x x j
  intro h
  use adm_pi.mpr (h · |>.1), eventually_all.mpr (h · |>.2) |>.mono μ _ hc J
  cases «k»
  exact eventually_all.mpr hc |>.mono fun _ hi _ _ r => funext (hi · r)
  exact Ctx.at_pi.mpr hc

end
theorem Known.neg [Q i Neg <| «X» i] (hx : W.Known «k» x) : W.Known «k» <| -x := hx.map _
theorem Known.add [Q i Add <| «X» i] : W.Known «k» x → W.Known «k» x' → W.Known «k» B x x' :=
  μ hx hx' hx.map₂ hx' _
theorem Known.sub [Q i Sub <| «X» i] : W.Known «k» x → W.Known «k» x' → W.Known «k» C x x' :=
  μ hx hx' hx.map₂ hx' _
theorem Known.mul [Q i Mul <| «X» i] : W.Known «k» x → W.Known «k» x' → W.Known «k» M x x' :=
  μ hx hx' hx.map₂ hx' _
theorem shiftSeq_local : V W.shiftSeq s «Local» A x ↔ W.Local A x := Iff.rfl
section
variable («W» : World L)
@[simp] theorem shiftSeq_zero : W.shiftSeq 0 = «W» := by simp [shiftSeq]
@[simp] theorem shift_zero : W.shift 0 = «W» := W.shiftSeq_zero
theorem shiftSeq_shiftSeq s t :
    V W.shiftSeq s shiftSeq t = W.shiftSeq B s t := by simp [shiftSeq, add_assoc]
theorem shift_shift a b :
    V W.shift a shift b = W.shift B a b := shiftSeq_shiftSeq ..
end
@[simp] theorem shiftSeq_typed : V W.shiftSeq s Typed I x ↔ W.Typed I x := Iff.rfl
@[simp] theorem shift_typed : V W.shift a Typed I x ↔ W.Typed I x := Iff.rfl

/-! ### Transport between charts -/

theorem assigns_iff : W.Assigns A x ↔ W.Local A x ∧ W.At 0 x := by
  simp only [Assigns, «Local», At, AtSeq, Known, Sum.elim_inr, Ctx.Assigns]
  rw [eventually_and, and_and_and_comm, and_self]; rfl

section
variable {c d : Chart L}
/-- For comparable charts, a supply-reflecting context map. -/
structure Transition (c d : Chart L) where
  f : Q i d.C i → c.C i
  map : R i ω f i G d.proj.map i ω = c.proj.map i ω
  ext : c.ctx.Ext d.ctx f
  supplies {«X» : ι → Type} [Q i Finite <| «X» i] [Q i AddCommGroup <| «X» i]
    «P» (x : Q i c.C i → «X» i) :
    d.ctx.Supplies «P» (μ i t x i <| f i t) ↔ c.ctx.Supplies «P» x

theorem transition (h : c ≤ d) : Nonempty <| Transition c d := by
  induction h with
  | refl => use k id, μ _ _ rfl, Ctx.ext_refl _, μ _ _ Iff.rfl
  | @«tail» d e _ h ih =>
    obtain ⟨g⟩ := ih
    obtain ⟨«k»⟩ := (by
      rcases h with h | f
      exact ⟨_, h.map, h.ctx.ext, μ _ _ h.ctx.supplies⟩
      use k Prod.fst, μ _ _ rfl, Ctx.att_ext .., μ _ _ f.supplies.att : Nonempty <|
        Transition ..)
    refine ⟨_, μ i ω J, g.ext.trans k.ext, J⟩
    rw [k.map, g.map]
    intro _ _ _ «P» x
    exact (k.supplies «P» μ i t x ..).trans <| g.supplies ..

theorem Transition.eval_lift (g : Transition ..) (x : Q i c.C i → «X» i) :
    d.eval F c.lift x = μ i t x i <| g.f i t := by
  funext
  rw [Chart.eval, Chart.lift, ← g.map, Chart.map_sectionMap]

theorem lift_adm (hc : W.root ≤ c) (x : Q i c.C i → «X» i) : W.Adm <| c.lift x := by
  apply eventually_ge hc |>.mono
  intro d hd
  obtain ⟨g⟩ := transition hd
  rw [Chart.Recovers, g.eval_lift]
  exact .of_forall μ i ω congrArg _ <| g.map ..

variable {x : Q i c.C i → «X» i}
section
variable (hc : W.root ≤ c)
include hc
theorem lift_local (h : W.ctx c |>.«Local» A x) : W.Local A <| c.lift x := by
  use lift_adm hc _, eventually_ge hc |>.mono μ d hd J
  obtain ⟨g⟩ := transition hd
  rw [g.eval_lift]
  exact h.ext <| g.ext.shift _

theorem lift_at (h : W.ctx c |>.At s x) : W.AtSeq s <| c.lift x := by
  use lift_adm hc _, eventually_ge hc |>.mono μ d hd J
  obtain ⟨g⟩ := transition hd
  rw [g.eval_lift]
  exact h.ext <| g.ext.shift _
end

section
variable [Q i Finite F «X» i] [Q i AddCommGroup F «X» i] {«P»}
theorem ctx_supplies : V W.ctx c Supplies «P» x ↔ c.ctx.Supplies (P.shift <| -W.offset) x := by
  rw [← Ctx.supplies_shift , ctx, Ctx.shift_shift, add_neg_cancel, Ctx.shift_zero]

theorem lift_supplies (hc : W.root ≤ c) : W.Supplies «P» F c.lift x ↔ V W.ctx c Supplies «P» x := by
  rw [Supplies, and_iff_right <| lift_adm hc x]
  apply Iff.trans _ <| eventually_const (f := W.charts)
  apply eventually_congr
  apply eventually_ge hc |>.mono
  intro d hd
  obtain ⟨g⟩ := transition hd
  rw [g.eval_lift, ctx_supplies, ctx_supplies, g.supplies]
end

theorem ctx_ofCtx (Γ : Ctx L «C») : V ofCtx Γ ctx V ofCtx Γ root = Γ := Γ.shift_zero

variable {Γ : Ctx L «C»} {x : Q i «C» i → «X» i}
theorem generic_typed (h : Γ.Typed I x) : ofCtx Γ |>.Typed I μ i ω x i <| generic Γ i ω :=
  local_atom.mp <| lift_local («W» := ofCtx Γ)  le_rfl <| h.mono k Env.local_atom.mpr

theorem generic_assigns (h : Γ.Assigns A x) :
    ofCtx Γ |>.Assigns A μ i ω x i <| generic Γ i ω :=
  assigns_iff.mpr
    ⟨lift_local («W» := ofCtx Γ)  le_rfl <| h.1,
      lift_at («W» := ofCtx Γ)  le_rfl <| by rw [ctx_ofCtx]; exact h.2⟩

theorem generic_supplies [Q i Finite <| «X» i] [Q i AddCommGroup <| «X» i] {«P» } :
    V ofCtx Γ Supplies «P» (μ i ω x i <| generic Γ i ω) ↔ Γ.Supplies «P» x := by
  exact lift_supplies («W» := ofCtx Γ) (x := x) le_rfl |>.trans <| by rw [ctx_ofCtx]
end

/-! ### Assignments and temperature -/

section
variable («W» : World L)
theorem shiftSeq_ctx s c :
    V W.shiftSeq s ctx c = V W.ctx c shift s := Ctx.shift_shift .. |>.symm
theorem at_const a (f : Q i «X» i) : W.At a μ i _ f i :=
  mk Res adm_const .of_forall k Ctx.at_const ..
end
section
variable (hx : W.Assigns A x)
include hx
theorem Assigns.zero : W.At 0 x := assigns_iff.mp hx |>.2
theorem Assigns.loc : W.Local A x := assigns_iff.mp hx |>.1
theorem Assigns.typed {f : Q i «X» i → Y i}
    (hf : tail i «u» V A i Typed I <| f i) : W.Typed I μ i «w» f i <| x i «w» :=
  local_atom.mp <| hx.loc.map <| hf.mono k Env.local_atom.mpr
end

theorem assigns_atom : W.Assigns (ν i Env.atom I _) x ↔ W.Typed I x ∧ W.At 0 x := by
  rw [assigns_iff, local_atom]

theorem At.cool (hx : W.At a x) (h : Q r temp r b ≤ temp r a) : W.At b x :=
  mk hx.1 hx.2.mono μ _ hc hc.cool <| .of_forall k h
theorem AtSeq.cool_on : W.AtSeq s x → W.Typed I x → (tail i «u» Local r I temp r F t i ≤ temp r
    F s i) → W.AtSeq t x :=
  names hx hi h mk hx.1 hx.2.and hi.2 |>.mono μ _ hc hc.1.cool_on hc.2 h

theorem At.cool_on (hx : W.At a x) (hi : W.Typed I x) (h : Local r I temp r b ≤ temp r a) :
    W.At b x := AtSeq.cool_on hx hi <| .of_forall k h
theorem Assigns.map (hx : W.Assigns A x) {f : Q i «X» i → Y i}
    (hf : tail i «u» V A i «Local» F «B» i <| f i) : W.Assigns «B» μ i «w» f i <| x i «w» :=
  assigns_iff.mpr mk F hx.loc.map hf hx.zero.map _

theorem assigns_prod {z } :
    W.Assigns (ν i A i |>.prod <| «B» i) z ↔
      W.Assigns A (μ i «w» z i «w» |>.1) ∧ W.Assigns «B» μ i «w» z i «w» |>.2 := by
  constructor
  exact ν h ⟨h.map <| .of_forall k Env.local_fst,
                   h.map <| .of_forall k Env.local_snd⟩
  exact fun mk hx hy => assigns_iff.mpr ⟨local_prod.mpr mk hx.loc hy.loc, hx.zero.pair hy.zero⟩

theorem assigns_pi {κ } [Finite κ] {«X» : κ → ι → Type}
    {A : R j i Env _} {x : W.Val ν i Q j «X» j i} :
    W.Assigns (ν i Env.pi ν j A ..) x ↔
      Q j W.Assigns F A j μ i «w» x i «w» j := by
  simp_rw [assigns_iff]
  simp only [local_pi, known_pi, forall_and]

theorem shiftSeq_atSeq : V W.shiftSeq t AtSeq s x ↔ W.AtSeq C s t x := by
  simp  [AtSeq, Known, Sum.elim_inr]
  simp_rw [shiftSeq_ctx, Ctx.at_shift]
  rfl

theorem shift_at : V W.shift b At a x ↔ W.At C a b x := shiftSeq_atSeq
theorem assigns_shift : V W.shiftSeq s Assigns A x ↔ W.Local A x ∧ W.AtSeq (-s) x := by
  rw [assigns_iff, shiftSeq_local]
  change _ ∧ V W.shiftSeq s AtSeq 0 x ↔ _
  rw [shiftSeq_atSeq, zero_sub]

theorem Typed.finite : W.Typed I x → tail i «u» V Set.range F x i Finite := by
  intro h
  obtain ⟨c,hc⟩ := h.1.exists
  refine hc.mono μ i hi V Set.finite_range G c.eval x i subset J
  rintro _ ⟨ω,rfl⟩
  exact mk _ hi ω

theorem Adm.exists_at : W.Adm x → ∃ t : ι → ℝ, W.AtSeq (up <| t ·) x := by
  intro h
  obtain ⟨c,hc,r⟩ := W.eventually_root_le.and h |>.exists
  obtain ⟨t,ht⟩ := W.ctx c |>.exists_at
  use t
  exact X lift_at hc w ht.map c.eval x congr <| r.mono k funext

/-! ### Supply and witnesses -/

section
variable {b b' : Q i Body F L.lab i F «X» i}
theorem free_comap {f : Q i Y i → «X» i} :
    W.Free (ν i b i |>.comap <| f i) y ↔
      W.Adm y ∧ W.Free b μ i «w» f i <| y i «w» := by
  simp only [Free, Body.comap_comap, Function.comp_def]
  use ν h receipt h.1 F h.1.map f h.2, ν h mk h.1 h.2.2

theorem free_sum {κ : Type} [Fintype κ] {b : κ → Q i Body ..} :
    W.Free (S j b j ·) x ↔ W.Adm x ∧ Q j W.Free F b j x := by
  simp only [Free, Body.comap_sum, Ctx.free_sum, Finset.mem_univ, forall_true_left, eventually_all]
  use ν h ⟨h.1, (⟨h.1,h.2 ·⟩)⟩, ν h ⟨h.1, (h.2 · |>.2)⟩
end

variable [Q i Finite F «X» i] [Q i AddCommGroup F «X» i]
variable [Q i Finite F Y i] [Q i AddCommGroup F Y i]
variable {«P» «Q»}
section
variable (h : W.Supplies «P» x)
include h in
theorem Supplies.congr (he : tail i «u» x i = x' i) : W.Supplies «P» x' :=
  ⟨h.1.of_factors <| he.mono μ i hi by rw [hi]; simp, h.2.mono μ _ hc hc.congr
      <| he.mono μ i hi by
    unfold Chart.eval; rw [hi]⟩

theorem supplies_const («W» : World L) «P» (x : Q i «X» i) : W.Supplies «P» μ i _ x i :=
  mk Res adm_const .of_forall k Ctx.supplies_const ..
include h in
theorem Supplies.neg : W.Supplies «P» <| -x :=
  mk F h.1.map _ h.2.mono μ _ hc hc.neg
include h in
theorem Supplies.add (h' : W.Supplies «P» x') : W.Supplies «P» <| x+x' :=
  ⟨h.1.pair h'.1 |>.map μ _ z z.1 + z.2,
    h.2.and h'.2 |>.mono μ _ hc hc.1.add hc.2⟩

theorem supplies_shift : V W.shiftSeq s Supplies F P.shift s x ↔ W.Supplies «P» x := by
  unfold Supplies
  simp_rw [shiftSeq_ctx, Ctx.supplies_shift]
  rfl

theorem supplies_tap : W.Supplies F Raw.tap s x ↔ W.AtSeq s x := by
  simp [Supplies, AtSeq, Known, Ctx.supplies_tap]

theorem supplies_prod :
    W.Supplies F P.prod «Q» (μ i «w» (x i «w», y i «w»)) ↔
      W.Supplies «P» x ∧ W.Supplies «Q» y := by
  unfold Supplies
  rw [and_and_and_comm, ← eventually_and]
  exact and_congr
    ⟨ν h ⟨h.map k Prod.fst, h.map k Prod.snd⟩, ν h h.1.pair h.2⟩
    <| eventually_congr <| .of_forall k Ctx.supplies_prod

include h in
theorem Supplies.eval {c } : W.root ≤ c → c.Recovers x → V W.ctx c Supplies «P»
    F c.eval x :=
  μ hc r lift_supplies hc |>.mp <| h.congr <| r.mono μ _ hi funext hi |>.symm
end

/-- Saturation: supply is equivalent to occurrence, with an actual seed value as witness. -/
theorem supplies_iff :
    W.Supplies «P» x ↔ E y W.Local P.B y ∧
      W.Free P.b μ i «w» (x i «w», y i «w») := by
  constructor
  intro h
  obtain ⟨c,hc,r⟩ := W.eventually_root_le.and h.1 |>.exists
  -- Attach in the original coordinate frame.
  let P' := P.shift <| -W.offset
  obtain ⟨p,hp,hmap⟩ := exists_att  P' _ <| ctx_supplies.mp <| h.eval hc r
  let d : Chart L := .«mk» _ G c.ctx.att P' F c.eval x p
  have hd : W.root ≤ d := hc.trans hp
  let x' : Q i d.C i → «X» i := μ i t c.eval x i t.1
  obtain ⟨y,hy,hf⟩ := (by
    rw [← Ctx.occurs_shift , ctx, Ctx.shift_shift, add_neg_cancel, Ctx.shift_zero]
    exact c.ctx.occurs_att .. : W.ctx d |>.Occurs «P» x')
  use d.lift y, lift_local hd hy, h.1.pair <| lift_adm hd y, eventually_ge hd |>.mono μ z hz J
  obtain ⟨g⟩ := transition hz
  apply V hf.ext F g.ext.shift W.offset congr
  filter_upwards [(r.mono μ _ hi funext (X congrArg _ Res hmap trans
      <| hi ·): tail i «u» d.lift x' i = x i)] with i hi
  simp  [Body.comap_comap, Function.comp_def]
  apply congrArg _
  funext
  simp  [Chart.eval, ← hi, Chart.lift, ← g.map, Chart.map_sectionMap]
  rintro ⟨y,hy,hf⟩
  use hf.1.map k Prod.fst, hy.2.and hf.2 |>.mono μ _ hc Ctx.Occurs.supplies receipt _ hc.1 hc.2

theorem supplies_pi {κ } [Fintype κ] {«X» : κ → ι → Type}
    [R j i Finite <| «X» j i] [R j i AddCommGroup <| «X» j i]
    {«P» } {x : W.Val ν i Q j «X» j i} :
    W.Supplies F Raw.pi «P» x ↔ Q j W.Supplies F «P» j μ i «w» x i «w» j := by
  simp_rw [supplies_iff]
  constructor
  exact fun ⟨y, hy, hf⟩ j => receipt _ G local_pi.mp hy j (free_comap.mp <| free_sum.mp hf |>.2 j).2
  intro h
  choose y hy hf using h
  have had := adm_pi (x := x).mpr ν j (hf j).1.map k Prod.fst
  have hloc  := local_pi.mpr hy
  exact ⟨_, hloc, free_sum.mpr ⟨had.pair hloc.1, (free_comap.mpr ⟨had.pair hloc.1, hf ·⟩)⟩⟩
