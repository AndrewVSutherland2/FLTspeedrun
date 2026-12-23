-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.ProbeCalculus.ProbeBasic
open scoped PointwiseFamily
noncomputable section
namespace OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Cone Filter
open scoped Classical
variable {ι «u»} {L : Series «u»} {«W» : World L}
  {«X» Y : ι → Type}
  {«C» : ι → Type} [ΣK i Finite «C»] [ΣK i Nonempty «C»]
variable {I «J» a b c}
variable {x} [ΣK i Finite «X»] [ΣK i AddCommGroup «X»]
variable [ΣK i Finite Y] [ΣK i AddCommGroup Y]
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
  toFun z := ((z.1.1, x z.1.1 + z.1.2.1, z.2), z.1.2.2)
  invFun z := ((z.1.1, -x z.1.1 + z.1.2.1, z.2), z.1.2.2)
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
    simp  [prod_b, att_b, Raw.port_b, Body.comap_add, Body.comap_comap,
      Function.comp_def, portSwap, Equiv.coe_fn_mk, neg_add_cancel_left]
    grind

variable {Γ : Ctx L «C»} {x : Q i «C» i → «X» i} («P») {«Q» }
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
section
variable («P» : Probe L I «X»)
/-- Length, the port cost above seed cost. -/
def len := P.rep.len I
theorem len_def : P.len = P.rep.len I := rfl
end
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
  grind [len_mk, lt_add_of_pos_left]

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
  simp [seed_b, ask, Body.comap_comap, Function.comp_def, map_zero]

theorem seed_tr I : (P.tr I «Q» f).seed = X P.ask «Q» f port I := by
  refine Ctx.ext rfl <| funext ν i J
  simp [seed_b, port_b, tr, ask, Body.comap_comap, Function.comp_def, zero_add]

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
        rfl⟩ : P.ask «Q» f |>.port I |>.Iso (P.port I |>.att «Q» μ i z f i z.1)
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
        rfl⟩ : V V P.port I prod F Q.port «J» Iso (P.tr I «Q» f |>.port «J»)
            <| trEquiv «P» «Q» f).price, Ctx.price_prod, seed_ask, seed_price_prod]
  abel
end Raw

def Probe.cap («P» : Probe L I «X») (a : Plane)  :=
  P.len - (Probe.tap a : Probe L I «X»).len

namespace Probe
section
variable («P» «Q» : Probe L I «X»)
def defect := («P» ⊔ «Q»).len - Q.len
def Close (d : Asymptotic «u»)  := P.defect «Q» ≤ d ∧ Q.defect «P» ≤ d
theorem len_ask_add_tr («P» : Probe L I «X») («Q» : Probe L «J» Y) f : I ≤ «J» → X P.ask «Q» f len +
    X P.tr «Q» f len = P.len + Q.len :=
  by
  intro h
  simpa [ask, tr, len_mk, len_def «P», len_def «Q»] using P.rep.len_ask_add_tr Q.rep f h

theorem len_sup_add_len_inf : («P» ⊔ «Q»).len + («P» ⊓ «Q»).len = P.len + Q.len :=
  len_ask_add_tr «P» «Q» _ le_rfl
end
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

variable {«P» «Q» «R» : Probe L I «X»}
namespace Probe
theorem defect_nonneg («P» «Q» : Probe L I «X») : Z P.defect «Q» := sub_nonneg.mpr <| len_mono
  le_sup_right
@[simp] theorem defect_eq_zero : P.defect «Q» = 0 ↔ «P» ≤ «Q» := by
  rw [defect, sub_eq_zero, ← sup_eq_right]
  use ν h eq_of_len le_sup_right h.symm |>.symm, congrArg len

@[simp] theorem defect_le_zero : P.defect «Q» ≤ 0 ↔ «P» ≤ «Q» := by
  rw [← defect_eq_zero]
  use (le_antisymm · <| defect_nonneg _ _), Eq.le

@[simp] theorem defect_self («P» : Probe L I «X») : P.defect «P» = 0 := by simp
theorem defect_of_ge : «Q» ≤ «P» → P.defect «Q» = P.len - Q.len := by
  intro h
  rw [defect, sup_eq_left.mpr h]
theorem defect_eq_sub_inf («P» «Q» : Probe L I «X») : P.defect «Q» = P.len - («P» ⊓ «Q»).len := by
  rw [defect, sub_eq_sub_iff_add_eq_add, len_sup_add_len_inf]

theorem len_sub_le_defect («P» «Q» : Probe L I «X») : P.len - Q.len ≤ P.defect «Q» :=
  sub_le_sub_right F len_mono le_sup_left _
theorem defect_mono {P' Q' } : «P» ≤ P' → Q' ≤ «Q» → P.defect «Q» ≤ P'.defect Q' := by
  intro hp hq
  calc
    _ ≤ P'.defect «Q» := sub_le_sub_right F len_mono G sup_le_sup_right hp _ _
    _ ≤ P'.defect Q' := by
      rw [defect_eq_sub_inf, defect_eq_sub_inf]
      exact sub_le_sub_left F len_mono G inf_le_inf_left _ hq _

theorem defect_sup_right («P» «Q» «R»: Probe L I «X»): («P» ⊔ «R»).defect («Q» ⊔ «R»)
    ≤ P.defect «Q»:= by
  convert defect_mono («P» := «P») le_rfl <| le_sup_left using 1
  rw [defect, defect, sup_assoc, sup_eq_right.mpr le_sup_right]

theorem cap_nonneg (h : tap a ≤ «P») : Z P.cap a := sub_nonneg.mpr <| len_mono h
theorem defect_tap_right (h : tap a ≤ «P») : P.defect F tap a = P.cap a := defect_of_ge h
theorem defect_triangle («P» «Q» «R»: Probe L I «X»): P.defect «R» ≤ P.defect «Q»
    + Q.defect «R»:= by
  apply le_of_sub_nonpos
  rw [sub_add_eq_sub_sub_swap, sub_nonpos, defect, defect, sub_sub_sub_cancel_right]
  exact len_sub_le_defect _ _ |>.trans <| defect_sup_right _ _ _
end Probe

namespace World
/-- Supply of probes is closed under approximation in defect. -/
theorem has_of_approx : W.Typed I x → (Q ε OVal ε → E «Q» W.Has «Q» x ∧ P.defect «Q»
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
end World

/-! ### Lengths of products -/

namespace Raw
theorem port_pi {κ } [Fintype κ] {«X» : κ → ι → Type}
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
end Raw

variable {«P» «Q» «R» : Probe L I «X»}
namespace Probe
theorem len_pi {κ } [Fintype κ] {«X» : κ → ι → Type}
    [R j i Finite <| «X» j i] [R j i AddCommGroup <| «X» j i] («P» : Q j Probe L I <| «X» j) :
    V pi «P» len = S j V «P» j len := by
  have he := mk_pi (I := I) («P» · |>.rep)
  simp at he
  rw [← he, len_mk]
  simp_rw [len_def]
  unfold Raw.len
  rw [Raw.port_pi .. |>.price, Ctx.price_pi, Raw.seed_price_pi, Finset.sum_sub_distrib]
