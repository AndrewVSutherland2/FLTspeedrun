-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.ProbeCalculus.ReadLogic
open scoped PointwiseFamily
noncomputable section
namespace OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Cone Filter
variable {ι : Type} {«u»} {L : Series «u»} {«W»}
  {«X» Y «Z» : ι → Type}
  {A : Q i Env F «X» i} {«B» : Q i Env F Y i}
variable {t}
  {D : ι → Type} [ΣK i Finite D] [ΣK i Nonempty D]
  {H : ι → Type} [ΣK i Finite H] [ΣK i Nonempty H]
  {Γ : Ctx L D} {Δ : Ctx L H}
abbrev grid (x : Q i D i → «X» i) (y : Q i H i → Y i) i (z : D i × H i) := (x i z.1, y i z.2)
theorem Ctx.Assigns.prod {x y}: Γ.Assigns A x → Δ.Assigns «B» y → V Γ.prod Δ Assigns
    (ν i A i |>.prod <| «B» i) G grid x y :=
  by
  intro hx hy
  refine mk J V hx.2.ext F Γ.prod_ext_left Δ pair <| hy.2.ext <| Γ.prod_ext_right Δ
  filter_upwards [hx.1, hy.1] with i hx hy
  exact fun _ _ _ h => mk F hx h.1 hy h.2

variable [ΣK i Finite «X»] [ΣK i Nonempty «X»]
  {«R» «S» «T» : Read L A} {d e}
variable {x}
variable [ΣK i Finite Y] [ΣK i Nonempty Y]
variable {y}
namespace Read
abbrev left («B» : Q i Env <| Y i) («R» : Read L A) : Read L ν i A i |>.prod <| «B» i :=
  R.comap k Prod.fst
abbrev right (A : Q i Env <| «X» i) («S» : Read L «B») : Read L ν i A i |>.prod <| «B» i :=
  S.comap k Prod.snd
end Read

namespace Ctx
open Read
variable (hx : Γ.Assigns A x) (hy : Δ.Assigns «B» y)
include hx hy
theorem eval_left («S» : Read L A) :
    V Γ.prod Δ eval F S.left «B» G grid x y = Γ.eval «S» x := by
  rw [eval_comap <| hx.prod hy]
  exact inc_prod_left _ _ _ μ i z S.rep.f ..

/-- Telescope with a reading only on the right: can evaluate it in
isolation on the right, then the main reading on the product context
with this ticket requested on the right. -/
theorem eval_sup_right «T» («R» : Read L ν i A i |>.prod <| «B» i) :
    V Γ.prod Δ eval (T.right A ⊔ «R») G grid x y =
      Δ.eval «T» y + V Γ.prod G Δ.request T.rep y eval «R» (grid x μ i z y i z.1) := by
  rw [(by
    rw [← comap_mk <| Eventually.of_forall k Env.local_snd, mk_rep] : T.right A = Read.mk
      ..), eval_mk_sup <| hx.prod hy]
  let r i z := T.rep.f i <| y i z
  exact congrArg₂ _ (inc_prod_right _ _ _ r)
    <| Γ.prod_att_right Δ _ r |>.eval «R» <| grid x μ i z y i z.1
end Ctx

namespace Read
open Ctx
theorem cost_on_prod («R» : Read L ν i A i |>.prod <| «B» i) :
    R.cost = V X base L A prod G base L «B» eval «R» (grid (k id) k id) := by
  have auxLemma (L : Series «u») (A : Q i Env <| «X» i) («B» : Q i Env <| Y i) :
    base L (ν i A i |>.prod <| «B» i) = X base L A prod G base L «B»
  refine Ctx.ext rfl J
  funext
  simp  [prod_b, base_b, Body.comap_tap, Function.id_comp, ← Body.tap_pair]
  rfl
  rw [cost, auxLemma]; rfl

theorem cost_prod («R» : Read ..) («S» : Read L «B») :
    (R.left «B» ⊔ S.right A).cost = R.cost + S.cost := by
  have hx := assigns_base L A
  have hy := assigns_base L «B»
  rw [cost_on_prod, sup_comm, eval_sup_right hx hy,
    eval_left hx <| hy.ext <| base .. |>.request_ext .., add_comm]
  rfl

theorem cost_left («B» : Q i Env <| Y i) («R» : Read L A) : V R.left «B» cost = R.cost := by
  rw [cost_on_prod, eval_left Res assigns_base <| assigns_base ..]; rfl

theorem cost_right (A : Q i Env <| «X» i) («S» : Read L «B») : V S.right A cost = S.cost := by
  have h := cost_prod (⊥ : Read L A) «S»
  rwa [left, comap_bot <| Eventually.of_forall k Env.local_fst,
    bot_sup_eq, cost_bot, zero_add] at h
end Read

section -- Pi
variable {κ} [Fintype κ] {«X» : κ → ι → Type}
variable [R j i Finite G «X» j i] [R j i Nonempty G «X» j i]
  {A : R j i Env G «X» j i}
abbrev ProbeRequest.pi (p : Q j ProbeRequest L <| «X» j) : ProbeRequest L ν i Q j «X» j i :=
  ⟨_, Raw.pi (p · |>.«P»), names i x j p j |>.f i <| x j⟩
theorem Ctx.base_pi (L : Series «u») (A : R j i Env <| «X» j i) :
    base L (ν i Env.pi ν j A ..) =
      pi (base L <| A ·) := by
  refine Ctx.ext rfl J
  funext
  simp
  exact tap_pi ..

open World
variable («R» : Q j Read L <| A j)
theorem Read.sup_pi :
    (Finset.univ.sup ν j «R» j |>.comap μ _ x x j :
      Read L ν i Env.pi ν j A ..) =
      Read.mk _ (ProbeRequest.pi («R» · |>.rep)) := by
  apply ext
  intro «W» x hx
  simp  [sees_finset_sup, Finset.mem_univ, forall_true_left,
    sees_mk, hx, true_and, ProbeRequest.pi, supplies_pi]
  apply forall_congr'
  intro j
  rw [sees_comap, and_iff_right hx]
  conv_lhs => rw [← Read.mk_rep <| «R» j]
  rw [sees_mk, and_iff_right <| assigns_pi.mp hx j]
  exact Eventually.of_forall fun _ _ _ _ h => h j

theorem Read.cost_pi :
    (Finset.univ.sup ν j «R» j |>.comap μ _ x x j :
      Read L ν i Env.pi ν j A ..).cost =
        S j V «R» j cost := by
  rw [sup_pi, cost, Ctx.eval_mk <| Ctx.assigns_base .., Ctx.base_pi]
  exact Ctx.inc_pi ..
end -- Pi

/-! ### Decoupling and fresh variables -/

namespace Ctx
variable {«R» : Read L (ν i V A i prod F «B» i)} {«S» : Read L A} {«T» : Read L «B»}
  (hx : Γ.Assigns A x) (hy : Δ.Assigns «B» y)
include hx hy
theorem eval_unlock
    (U: Read ..): S.left «B» ≤ «R» ⊔ U.right A → Γ.eval «S» x ≤ V Γ.prod Δ eval «R» G grid x y := by
  intro hs
  obtain ⟨t,ht,h⟩ := (eventually_ge_atTop 0 |>.and
    <| Δ.supplies_shift_up U.rep.P μ i z U.rep.f ..).exists
  let Δ' := Δ.shift (up <| t ·)
  have hy' : Δ'.Assigns .. :=
    mk hy.1 at_shift.mpr <| hy.2.cool <| Eventually.of_forall μ i _ by simpa using ht i
  -- Supplied advice contributes zero, even after requesting R.
  have «k» := Γ.prod Δ' |>.request_ext R.rep <| grid x y
  rw [← eval_left hx hy' «S»]
  apply eval_mono F hx.prod hy' hs |>.trans
  rw [eval_sup <| hx.prod hy', eval_comap <| hx.prod hy' |>.ext «k»]
  exact add_eq_left.mpr V V h.ext F Γ.prod_ext_right Δ' ext «k» inc |>.trans_le
      <| inc_prod_shift_le _
    _ _ _ ht

theorem eval_decouple
    (ht: T.right A ≤ «R») (U: Read ..): S.left «B» ≤ «R» ⊔ U.right A → Γ.eval «S» x + Δ.eval «T» y ≤
        V Γ.prod Δ eval «R» G grid x y :=
  by
  intro hs
  rw [← sup_eq_right.mpr ht, eval_sup_right hx hy, add_comm]
  exact add_le_add le_rfl <| eval_unlock hx F hy.ext Res Δ.request_ext U hs

theorem eval_decouple'
    (hs: S.left «B» ≤ «R») (U: Read ..): T.right A ≤ «R» ⊔ U.left «B» → Γ.eval «S» x
        + Δ.eval «T» y ≤
        V Γ.prod Δ eval «R» G grid x y :=
  by
  intro ht
  let f i := Prod.swap (α := Y i) (β := «X» i)
  have hf : tail i «u» («B» i |>.prod _).«Local» (A i |>.prod _) <| f i :=
    Eventually.of_forall fun _ _ _ _ h => mk h.2 h.1
  rw [add_comm, ← (by
    rw [eval_comap <| hy.prod hx]
    exact Γ.iso_swap Δ |>.eval «R» <| grid x y : V Δ.prod Γ eval F R.comap f _ =
      (Γ.prod Δ).eval ..)]
  refine eval_decouple hy hx J U J
  have h := Read.comap_mono hf hs
  rwa [Read.comap_comap (Eventually.of_forall k Env.local_fst) hf] at h
  have h := Read.comap_mono hf ht
  rwa [Read.comap_sup hf, Read.comap_comap (Eventually.of_forall k Env.local_fst) hf,
    Read.comap_comap (Eventually.of_forall k Env.local_snd) hf] at h
end Ctx

namespace Read
open Ctx
theorem cost_decouple {«S» «T» : Read ..} {«R» }
    (ht: T.right A ≤ «R») (D: Read L «B»): S.left «B» ≤ «R» ⊔ D.right A → S.cost + T.cost
        ≤ R.cost:= by
  intro hs
  rw [cost_on_prod «R»]
  exact eval_decouple Res assigns_base Res assigns_base ht D hs

theorem cost_decouple' {«S» «T» : Read ..} {«R» }
    (hs: S.left «B» ≤ «R») (D: Read L A): T.right A ≤ «R» ⊔ D.left «B» → S.cost + T.cost
        ≤ R.cost:= by
  intro ht
  rw [cost_on_prod «R»]
  exact eval_decouple' Res assigns_base Res assigns_base hs D ht

theorem ub_fresh {D «T»: Read ..} {«E» } : E.UB ⊥ e → T.right A ≤ «E» ⊔ D.left «B» → V R.left «B» UB
    (S.left «B» ⊔ «E») d → R.UB «S» B d C e T.cost :=
  by
  intro he ht h «X» _ _ Γ x hx
  rw [← add_sub_assoc, ← add_sub_assoc, le_sub_iff_add_le]
  have hy := assigns_base L «B»
  have «k» := by
    have «k» := h.sup_right «E»
    simp at «k»
    simpa   using k.trans F he.sup_left _ <| hx.prod hy
  rw [eval_left hx hy] at «k»
  exact le_trans (eval_decouple' hx hy le_sup_left D <| ht.trans <| sup_le_sup le_sup_right le_rfl)
    «k»

theorem bound_fresh {D «T» : Read ..} {«E» } : E.Bound ⊥ e → T.right A ≤ «E» ⊔ D.left «B» →
    V R.left «B» Bound (S.left «B» ⊔ «E») d → R.Bound «S» B d C e T.cost :=
  by
  intro he ht h U
  rw [← add_sub_assoc, ← add_sub_assoc, le_sub_iff_add_le]
  have «k» := by
    have «k» := h.sup_right «E»
    simp at «k»
    simpa only [sup_bot_eq] using k.trans F he.sup_left _ <| U.left «B»
  have left_sup («R» U : Read L A) : («R» ⊔ U).left «B» = R.left «B» ⊔ U.left «B» :=
    comap_sup (Eventually.of_forall k Env.local_fst) ..
  rw [sup_right_comm, ← left_sup, ← left_sup, cost_left] at «k»
  exact le_trans W cost_decouple' le_sup_left D F ht.trans G sup_le_sup le_sup_right le_rfl «k»
