-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.ProbeCalculus.ReadInterpolation
import OAI.NumberTheory.Beal.ProbeCalculus.ProbeAngular
noncomputable section
namespace OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Cone Filter
section
open scoped Classical
variable {ι κ : Type} («u» : Ultrafilter ι) {v : Ultrafilter κ} {L : ι → Series v}
variable {«X» Y : ι → κ → Type} {A : R i j Env G «X» i j} {«B» : R i j Env G Y i j}
section
abbrev ProbeRequest.pack (p : Q i ProbeRequest F L i <| «X» i) :
    ProbeRequest G Series.pack «u» L ν z «X» z.1 z.2 :=
  ⟨_, Raw.pack «u» (p · |>.«P»), ν z p z.1 |>.f z.2⟩

namespace Ctx
variable {«u»}
variable {D : ι × κ → Type} [Q z Finite F D z] [Q z Nonempty F D z]
variable {Γ : Ctx G Series.pack «u» L D} {Δ : Q i Ctx F L i (ν j D (i,j))}
variable {x : Q z D z → «X» z.1 z.2}
def Slices (Γ : Ctx G Series.pack «u» L D) (Δ : Q i Ctx F L i ν j D (i,j))  :=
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
  simp  [Ctx.charge, inc, Asymptotic.pack_sub]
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
end

/-! ### Packing reads -/

section
namespace Read
variable [R i j Finite G «X» i j] [R i j Nonempty G «X» i j]
variable («R» «S» : Q i Read F L i F A i)
def pack  : Read G Series.pack «u» L ν z A z.1 z.2 :=
  «mk» _ <| ProbeRequest.pack «u» («R» · |>.rep)

section
variable {«u» «R» «S»}
variable {p q : Q i ProbeRequest F L i F «X» i}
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

variable {«u»}
variable {«R» «S»}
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
    (ProbeRequest.pack «u» p).P.seed.price = Asymptotic.pack «u» v (p · |>.P.seed.price) :=
        Ctx.Slices.price <| .of_forall μ _ _ .intro rfl rfl
  let p i := «k» i |>.p
  let q i := «k» i |>.p.rebody V «k» i v₁
  let m i := «k» i |>.p.rebody V «k» i vm
  refine .intro ⟨ProbeRequest.pack «u» p, _, _, _,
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
      ∃ a b c, Nonempty (Blend t a b c) ∧ (Interp t F «R» i F «S» i F Rm i →
        a.UB F «R» i localVal ∧ b.UB F «S» i localVal ∧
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
end

/-! ### Packing probes -/
variable {L : ι → Series v}
variable {I «J» : Sector}
namespace Probe
variable [R i j Finite G «X» i j] [R i j AddCommGroup G «X» i j]
    [R i j Finite G Y i j] [R i j AddCommGroup G Y i j]
variable («P» «Q» : Q i Probe F L i I F «X» i)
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
  simp  [pack, defect_pack_raw, mk_rep]

theorem pack_tap a : pack «u» (ν i (tap a : Probe F L i I <| «X» i)) = tap a := by
  simp  [tap, tapSeq, ← mk_pack]

theorem len_pack : X pack «u» «P» len = Asymptotic.pack «u» v («P» · |>.len) := by
  rw [pack, len_mk]
  have he i : V «P» i len = («P» i).rep.len I := len_def _
  simp [he, Raw.len, Ctx.price, Asymptotic.pack_sub, Asymptotic.pack_mk]

theorem pack_shift a : pack «u» (ν i «P» i |>.shift a) = X pack «u» «P» shift a := by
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

theorem pack_res : «J» ≤ I → pack «u» (ν i «P» i |>.res «J») = X pack «u» «P» res «J» := by
  intro h
  show pack «u» (ν i «mk» ..) = («mk» ..).res «J»
  rw [← mk_pack,  mk_res _ h]

theorem pack_sup : pack «u» (ν i «P» i ⊔ «Q» i) = pack «u» «P» ⊔ pack «u» «Q» :=
  pack_ask ..
theorem pack_focus a: I ≤ «J» → pack «u» (ν i «P» i |>.focus «J» a)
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

variable {ι : Type} {«u» : Ultrafilter ι} {L : Series «u»} {«W» : World L}
variable {«X» Y «Z» : ι → Type}
variable {A : Q i Env F «X» i} {«B» : Q i Env F Y i} {«C» : Q i Env F «Z» i}
variable {I «J» K : Sector} {a b c : Plane} {s t : ι → Plane}
variable {D : ι → Type} [Q i Finite F D i] [Q i Nonempty F D i]
variable {H : ι → Type} [Q i Finite F H i] [Q i Nonempty F H i]
variable {Γ : Ctx L D} {Δ : Ctx L H}
section
variable [Q i Finite F «X» i] [Q i Nonempty F «X» i]
variable [Q i Finite F Y i] [Q i AddCommGroup F Y i]
def Probe.read («P» : Probe L I Y) (f : Q i «X» i → Y i)  :=
  Read.mk A receipt _ P.rep f

namespace World
variable {x : W.Val «X»}
theorem sees_read {f } (hf : tail i «u» V A i Typed I <| f i) {«P» : Probe L I Y} :
    W.Sees (P.read f : Read L A) x ↔
      W.Assigns A x ∧ W.Has «P» μ i «w» f i <| x i «w» := by
  rw [Probe.read, has_iff]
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
variable {f : Q i «X» i → Y i}
    (hf : tail i «u» V A i Typed I F f i)

include hf
section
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
end
theorem read_tap a : ((tap a : Probe L I Y).read f : Read L A) = Read.tap a f :=
  Read.ext names _ _ hx by simp [sees_read hf, sees_tap, has_tap, hx.typed hf]
theorem read_congr {g } (h : tail i «u» f i = g i) («P» : Probe L I Y) :
    (P.read f : Read L A) = P.read g := by
  apply Read.ext
  intro _ _ hx
  simp  [sees_read hf, sees_read <| by filter_upwards [hf,h] with i hi ki using ki ▸ hi, hx,
    true_and]
  constructor <;> exact ν «k» k.congr <| h.mono μ _ hi by rw [hi]

theorem read_ub_bot («P» : Probe L I Y) : (P.read f : Read L A).UB ⊥ <| P.defect <| tap 0 := by
  simpa [read_tap hf] using read_ub hf «P» <| tap 0
end Probe

namespace Read
variable [Q i Finite F «X» i] [Q i Nonempty F «X» i] {t : ℝ}
theorem interp_read_shift [Q i Finite <| Y i] [Q i AddCommGroup <| Y i]
    {f } (hf : tail i «u» V A i Typed I <| f i)
    («P» : Probe L I Y) (h : c = C 1 t • a + t • b) :
    Interp t (P.shift a |>.read f : Read L A)
      (P.shift b |>.read f) <| P.shift c |>.read f := by
  simpa [Probe.shift, Probe.shiftSeq, Probe.read_mk _ hf] using interp_ticket_shift ⟨_,P.rep,f⟩ h

variable [Q i Finite F Y i] [Q i Nonempty F Y i]
variable {f : Q i Y i → «X» i}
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
    hx, hx.map hf]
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
variable {κ : Type} {v : Ultrafilter κ}
variable {L : ι → Series v} {«X» Y : ι → κ → Type} {A : R i j Env G «X» i j}
variable [R i j Finite G «X» i j] [R i j Nonempty G «X» i j]
theorem pack_read [R i j Finite <| Y i j] [R i j AddCommGroup <| Y i j]
    («P» : Q i Probe _ I _) {f : R i j «X» .. → Y i j}
    (hf : tail i «u» tail j v (A ..).Typed I <| f i j) :
    pack «u» (ν i T w V «P» i read f i G Read F L i F A i) =
      X Probe.pack «u» «P» read ν z f z.1 z.2 := by
  rw [Probe.pack, Probe.read_mk _ <| eventually_tensor .. |>.mpr hf]
  exact pack_eq_mk (p := ν i .«mk» ..) _ <| .of_forall k rfl
