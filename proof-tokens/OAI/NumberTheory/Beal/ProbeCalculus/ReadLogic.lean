-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.ProbeCalculus.SaturationSupplies
noncomputable section
namespace OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Cone Filter
variable {ι} {«u» : Ultrafilter ι} {L : Series «u»} {«W» : World L}
  {«X» Y «Z» : ι → Type}
  {A : Q i Env F «X» i} {«B» : Q i Env F Y i} {«C» : Q i Env F «Z» i}
  {I : Sector} {b}
  {D : ι → Type} [Q i Finite F D i] [Q i Nonempty F D i]
  {H : ι → Type} [Q i Finite F H i] [Q i Nonempty F H i]
  {Γ : Ctx L D} {Δ : Ctx L H}
section
/-- A raw demand. -/
structure ProbeRequest (L : Series «u») («X» : ι → Type) where
  Y : ι → Type
  [fin : Q i Finite <| Y i] [grp : Q i AddCommGroup <| Y i]
  «P» : Raw L Y
  f : Q i «X» i → Y i
attribute [instance] ProbeRequest.fin ProbeRequest.grp
namespace ProbeRequest
def semantics A (p : ProbeRequest L «X») («W» : World L) (x : W.Val «X»)  :=
  W.Assigns A x ∧ W.Supplies p.P μ i «w» p.f i <| x i «w»
abbrev join (p q : ProbeRequest L «X») : ProbeRequest L «X» :=
  receipt _ F p.P.prod q.P μ i x (p.f i x, q.f i x)
abbrev empty (L : Series «u») «X» : ProbeRequest L «X» :=
  receipt _ F Raw.tap 0 μ _ _ ()
end ProbeRequest

def Read (L : Series «u») {«X» : ι → Type} (A : Q i Env <| «X» i)
    [Q i Finite <| «X» i] [Q i Nonempty <| «X» i]  :=
  ↥(Set.range <| ProbeRequest.semantics (L := L) A)

variable [Q i Finite F «X» i] [Q i Nonempty F «X» i]
  {«R» «S» : Read L A} {p q : ProbeRequest L «X»} {x}
def World.Sees («W» : World L) («R» : Read L A) (x : W.Val «X»)  := «R».1 «W» x

namespace Read
def «mk» (A : Q i Env <| «X» i) (p : ProbeRequest L «X») : Read L A := receipt _ p rfl
section
variable («R» : Read L A)
def rep := «R».2.choose
@[simp] theorem mk_rep : «mk» A R.rep = «R» := Subtype.ext «R».2.choose_spec
end
@[elab_as_elim, cases_eliminator] theorem ind {«M» : Read .. → Prop}
    («R» : Read L A) («mk» : Q p «M» <| «mk» A p) : «M» «R» := by
  rw [← mk_rep «R»]
  apply «mk»
end Read

@[simp] theorem World.sees_mk :
    W.Sees G Read.mk A p x ↔ W.Assigns A x ∧ W.Supplies p.P μ i «w» p.f i <| x i «w» := Iff.rfl
theorem World.Sees.assigns : W.Sees «R» x → W.Assigns A x := by
  intro hx
  cases «R»
  exact sees_mk.mp hx |>.1

theorem Read.ext (h : ∀ («W» : World L) x, W.Assigns A x →
    (W.Sees «R» x ↔ W.Sees «S» x)) : «R» = «S» := by
  apply Subtype.ext
  funext «W» x
  change W.Sees .. = W.Sees ..
  exact propext ⟨ν hx h «W» x hx.assigns |>.mp hx, ν hx h «W» x hx.assigns |>.mpr hx⟩

theorem World.sees_join :
    W.Sees G Read.mk A F p.join q x ↔
      W.Sees G Read.mk A p x ∧ W.Sees G Read.mk A q x := by
  simp
  rw [supplies_prod .., and_and_and_comm, and_self]

theorem World.sees_join_rep :
    W.Sees G Read.mk A F R.rep.join S.rep x ↔ W.Sees «R» x ∧ W.Sees «S» x := by
  rw [sees_join, Read.mk_rep, Read.mk_rep]

theorem World.sees_empty : W.Sees G Read.mk A Res ProbeRequest.empty x ↔ W.Assigns A x := by
  rw [sees_mk, and_iff_left <| supplies_const ..]

namespace Read
instance : SemilatticeSup <| Read L A where
  le «R» «S» := ∀ «W» (x : W.Val «X»), W.Sees «S» x → W.Sees «R» x
  le_refl _ _ _ := id
  le_trans _ _ _ h «k» «W» x hx := h «W» x <| «k» «W» x hx
  le_antisymm _ _ h «k» := ext names «W» x _ mk G «k» «W» x h «W» x
  sup «R» «S» := «mk» ..
  le_sup_left _ _ _ _ hx := World.sees_join_rep.mp hx |>.1
  le_sup_right _ _ _ _ hx := World.sees_join_rep.mp hx |>.2
  sup_le _ _ _ h «k» «W» x hx := World.sees_join_rep.mpr mk W h «W» x hx «k» «W» x hx
end Read

instance : OrderBot <| Read L A where
  bot := Read.mk ..
  bot_le _ _ _ hx := World.sees_empty.mpr hx.assigns

theorem Read.le_iff : «R» ≤ «S» ↔ ∀ («W» : World L) x, W.Sees «S» x → W.Sees «R» x := Iff.rfl

namespace World
theorem Sees.mono (hx : W.Sees «S» x) (h : «R» ≤ «S») : W.Sees «R» x := Read.le_iff.mp h «W» x hx
@[simp] theorem sees_bot : W.Sees (⊥ : Read L A) x ↔ W.Assigns A x := sees_empty
@[simp] theorem sees_sup : W.Sees («R» ⊔ «S») x ↔ W.Sees «R» x ∧ W.Sees «S» x := sees_join_rep
theorem sees_finset_sup {κ } {d : Finset κ} {«R» : κ → Read L A} :
    W.Sees F d.sup «R» x ↔ W.Assigns A x ∧ Local j d W.Sees F «R» j x := by
  classical
  induction d using Finset.induction with
  | empty => simp
  | insert j d hj ih =>
    simpa only [Finset.sup_insert,sees_sup,ih,Finset.forall_mem_insert] using and_left_comm
end World

theorem Read.mk_empty : «mk» A G ProbeRequest.empty L «X» = ⊥ := rfl
theorem Read.mk_join : «mk» A F p.join q = «mk» A p ⊔ «mk» A q :=
  ext names _ _ _ World.sees_join.trans World.sees_sup.symm
end

/-! ### Evaluation in a context -/

section
variable (Γ : Ctx L D) (p : ProbeRequest ..) (x : Q i D i → «X» i)
/-- Request a ticket. -/
abbrev Ctx.request :=
  Γ.att p.P μ i z p.f i <| x i z
abbrev Ctx.charge :=
  Γ.inc p.P μ i z p.f i <| x i z
abbrev Ctx.Fills :=
  Γ.Supplies p.P μ i z p.f i <| x i z
end

variable {p q : ProbeRequest L «X»}
theorem Ctx.request_ext (Γ : Ctx ..) (p : ProbeRequest L «X») (x : Q i D i → «X» i) :
    Γ.Ext G Γ.request p x k Prod.fst := att_ext ..

variable [Q i Finite F «X» i] [Q i Nonempty F «X» i]
  {«R» «S» «T» R' S' : Read L A} {d e : Asymptotic «u»}
  {x : Q i D i → «X» i}
/-- Evaluation. Canonical only on assignments. -/
def Ctx.eval (Γ : Ctx L D) («R» : Read L A) (x : Q i D i → «X» i)  := Γ.charge R.rep x
theorem Read.mk_le_iff :
    «mk» A p ≤ «mk» A q ↔
      ∀ D [Q i Finite <| D i] [Q i Nonempty <| D i]
        (Γ : Ctx L D) x, Γ.Assigns A x →
        Γ.Fills q x → Γ.Fills p x := by
  constructor
  intro h D _ _ Γ x hx hq
  exact World.generic_supplies.mp (h _ _ mk F World.generic_assigns hx World.generic_supplies
      (x:= μ i z q.f ..) |>.mpr hq).2
  exact fun h «W» x mk hx hq => receipt hx F hx.1.map p.f hx.2.and hq.2 |>.mono μ _ hc h _ _ _
      hc.1 hc.2

omit [Q i Finite <| «X» i] [Q i Nonempty <| «X» i] in
theorem Ctx.charge_le_add : Γ.Assigns A x → (∀ D [Q i Finite <| D i] [Q i Nonempty <| D i]
      (Γ : Ctx L D) x, Γ.Assigns A x →
      Γ.Fills q x → Γ.charge p x ≤ d) → Γ.charge p x ≤ Γ.charge q x + d := by
  intro hx h
  apply le_trans _ <| add_le_add le_rfl <| h _ _ _ F hx.ext Res Γ.request_ext <| Γ.supplies_att ..
  rw [inc_swap _ _ _ _ μ i z p.f ..]
  exact le_add_of_nonneg_right <| inc_nonneg _ _ _

namespace Ctx
variable (hx : Γ.Assigns A x)
include hx in
theorem charge_mono (h : Read.mk A p ≤ Read.mk A q) :
    Γ.charge p x ≤ Γ.charge q x := by
  rw [← add_zero <| Γ.charge q x]
  exact charge_le_add hx fun _ _ _ _ _ hy «k» =>
    Read.mk_le_iff.mp h _ _ _ hy «k» |>.inc.le

include hx in
theorem eval_mk p :
    Γ.eval G Read.mk A p x = Γ.charge p x :=
  le_antisymm G charge_mono hx V Read.mk_rep _ le <| charge_mono hx V Read.mk_rep _ ge

include hx in
theorem eval_mono (h : «R» ≤ «S») : Γ.eval «R» x ≤ Γ.eval «S» x :=
  by
  apply charge_mono hx
  simpa
theorem eval_nonneg (Γ : Ctx ..) («R» : Read L A) (x : Q i D i → «X» i) : Z Γ.eval «R» x :=
  inc_nonneg _ _ _
include hx in
theorem eval_bot : Γ.eval (⊥ : Read L A) x = 0 := by
  rw [← Read.mk_empty, eval_mk hx]
  exact supplies_const .. |>.inc

include hx in
/-- Evaluate the sup by requesting the first ticket. -/
theorem eval_mk_sup p «S» :
    Γ.eval (Read.mk A p ⊔ «S») x =
      Γ.charge p x + X Γ.request p x eval «S» μ i z x i z.1 := by
  cases «S»
  rw [← Read.mk_join, eval_mk hx, w eval_mk hx.ext Res Γ.request_ext]
  exact inc_prod ..
end Ctx

theorem Ctx.eval_sup (hx : Γ.Assigns A x) («R» «S» : Read L A) :
    Γ.eval («R» ⊔ «S») x =
      Γ.eval «R» x + X Γ.request R.rep x eval «S» μ i z x i z.1 := by
  simpa [eval] using eval_mk_sup hx R.rep «S»

theorem Read.le_of_eval (h : ∀ D
    [Q i Finite <| D i] [Q i Nonempty <| D i] (Γ : Ctx L D) x, Γ.Assigns A x →
    Γ.eval «S» x = 0 → Γ.eval «R» x ≤ 0) :
    «R» ≤ «S» := by
  rw [← mk_rep «R», ← mk_rep «S», mk_le_iff]
  intro D _ _ Γ x hx «k» D' _ _ Δ f e
  exact le_antisymm (h _ _ _ F hx.ext e V k.ext e inc) <| Δ.eval_nonneg «R» _

theorem Ctx.Iso.eval {f } (h : Γ.Iso Δ f) («R» : Read L A) x :
    Δ.eval «R» (μ i z x i <| f i z) = Γ.eval «R» x := h.inc R.rep.P μ i z R.rep.f ..

/-! ### Cost and upper bounds -/

namespace Ctx
/-- The base context: the letter tapped at zero. -/
@[simps] def base (L : Series «u») (A : Q i Env <| «X» i) : Ctx L «X» where
  A
  b i := Body.tap _ 0 id
  sep := Eventually.of_forall k Body.sep_tap _

variable (L : Series «u») (A : Q i Env <| «X» i)
theorem price_base : X base L A price = 0 := by
  simp [price, Costs.cost_tap_zero, Asymptotic.mk_const]

theorem assigns_base : base L A |>.Assigns A k id :=
  ⟨Eventually.of_forall k Env.local_id,
    at_body <| Eventually.of_forall k by simp⟩
end Ctx

namespace Read
def cost («R» : Read L A)  := Ctx.base L A |>.eval «R» k id
section
variable («R» «S» : Read L A) (d : Asymptotic «u»)
def UB :=
  ∀ ⦃D ⦄ [Q i Finite <| D i] [Q i Nonempty <| D i]
    ⦃Γ : Ctx L D⦄ ⦃x ⦄,
    Γ.Assigns A x → Γ.eval «R» x ≤ Γ.eval «S» x + d

def Bound := Q «T» («R» ⊔ «T»).cost ≤ («S» ⊔ «T»).cost + d
end
@[simp] theorem cost_bot : (⊥ : Read L A).cost = 0 := Ctx.eval_bot <| Ctx.assigns_base ..
theorem cost_mono : «R» ≤ «S» → R.cost ≤ S.cost := Ctx.eval_mono <| Ctx.assigns_base ..
theorem cost_nonneg («R» : Read L A) : Z R.cost := Ctx.eval_nonneg _ _ _
theorem le_iff_ub_zero : «R» ≤ «S» ↔ R.UB «S» 0 :=
  by
  constructor
  intro h _ _ _ _ _ hx
  simpa using Ctx.eval_mono hx h
  exact ν h le_of_eval fun _ _ _ _ _ hx «k» => by simpa  [«k»] using h hx

theorem UB.cost (h : R.UB «S» d) : R.cost ≤ S.cost + d := h <| Ctx.assigns_base ..
theorem ub_refl («R» : Read L A) : R.UB «R» 0 := le_iff_ub_zero.mp le_rfl
section
variable (h : R.UB «S» d)
include h
theorem UB.trans («k» : S.UB «T» e) : R.UB «T» <| d+e := by
  intro D _ _ Γ x hx
  rw [add_comm d, ← add_assoc]
  exact h hx |>.trans <| add_le_add F «k» hx le_rfl

theorem UB.mono (hr : R' ≤ «R») (hs : «S» ≤ S') : R'.UB S' d := by
  simpa using le_iff_ub_zero.mp hr |>.trans <| h.trans <| le_iff_ub_zero.mp hs

theorem UB.weaken (hd : d ≤ e) : R.UB «S» e :=
  fun _ _ _ _ _ hx => h hx |>.trans <| add_le_add le_rfl hd
theorem UB.sup_left «T» : «T» ⊔ «R» |>.UB («T» ⊔ «S») d := by
  intro D _ _ Γ x hx
  rw [Ctx.eval_sup hx, Ctx.eval_sup hx, add_assoc]
  exact add_le_add le_rfl <| w h hx.ext Res Γ.request_ext

theorem UB.sup_right «T» : «R» ⊔ «T» |>.UB («S» ⊔ «T») d := by
  rw [sup_comm «R», sup_comm «S»]
  exact h.sup_left «T»

theorem UB.sup («k» : R'.UB S' e) : «R» ⊔ R' |>.UB («S» ⊔ S') <| d+e :=
  h.sup_right _ |>.trans <| k.sup_left _
end
theorem ub_of_approx (h : Q ε OVal ε → R.UB «S» B d G Asymptotic.const «u» ε) : R.UB «S» d := by
  intro D _ _ Γ x hx
  apply Asymptotic.le_of_forall_le_add_const
  intro ε hε
  rw [add_assoc]
  exact h ε hε hx

theorem ub_finset_sup {κ } {d : Finset κ} {«R» «S» : κ → Read L A} {e }
    (h : Local j d V «R» j UB F «S» j <| e j) : d.sup «R» |>.UB F d.sup «S» <| d.sum e := by
  classical
  induction d using Finset.induction with
  | empty => simpa using ub_refl _
  | insert j d hj ih =>
    rw [Finset.sup_insert, Finset.sup_insert, Finset.sum_insert hj]
    exact (h j <| by simp).sup <| ih μ «k» hk by
      apply h «k»
      simp [hk]

theorem UB.bound (h : R.UB «S» d) : R.Bound «S» d := (h.sup_right · |>.cost)
theorem Bound.cost : R.Bound «S» d → R.cost ≤ S.cost + d := by
  intro h
  simpa using h ⊥
theorem bound_zero (h : «R» ≤ «S») : R.Bound «S» 0 := le_iff_ub_zero.mp h |>.bound

section
variable (h : R.Bound «S» d)
include h
theorem Bound.trans («k» : S.Bound «T» e) : R.Bound «T» <| d+e := by
  intro U
  rw [add_comm d, ← add_assoc]
  exact h U |>.trans <| add_le_add F «k» U le_rfl

theorem Bound.mono (hr : R' ≤ «R») (hs : «S» ≤ S') : R'.Bound S' d := by
  simpa using bound_zero hr |>.trans <| h.trans <| bound_zero hs

theorem Bound.weaken (hd : d ≤ e) : R.Bound «S» e :=
  ν «T» h «T» |>.trans <| add_le_add le_rfl hd
theorem Bound.sup_right «T» : «R» ⊔ «T» |>.Bound («S» ⊔ «T») d := by
  intro
  rw [sup_assoc, sup_assoc]
  exact h _

theorem Bound.sup_left «T» : «T» ⊔ «R» |>.Bound («T» ⊔ «S») d := by
  rw [sup_comm .., sup_comm «T» «S»]
  exact h.sup_right «T»
end

theorem bound_finset_sup {κ } {d : Finset κ} {«R» «S» : κ → Read L A} {e }
    (h : Local j d V «R» j Bound F «S» j <| e j) : d.sup «R» |>.Bound F d.sup «S» <| d.sum e := by
  classical
  induction d using Finset.induction with
  | empty => simpa using bound_zero le_rfl
  | insert j d hj ih =>
    rw [Finset.sup_insert, Finset.sup_insert, Finset.sum_insert hj]
    exact (h j <| by simp).sup_right _ |>.trans <| (ih μ «k» hk by
      apply h «k»
      simp [hk]).sup_left _
end Read

/-! ### Pullback of a read -/

omit [Q i Finite <| «X» i] [Q i Nonempty <| «X» i] in
theorem Ctx.Assigns.map {x } (hx : Γ.Assigns A x)
    {f : Q i «X» i → Y i} (hf : tail i «u» V A i «Local» F «B» i <| f i) :
    Γ.Assigns «B» μ i z f i <| x i z := by
  refine mk J hx.2.map f
  filter_upwards [hx.1,hf] with i hi ki using ki.comp hi

omit [Q i Finite <| «X» i] [Q i Nonempty <| «X» i] in
theorem Ctx.Assigns.typed {x } (hx : Γ.Assigns A x)
    {f : Q i «X» i → Y i} (hf : tail i «u» V A i Typed I <| f i) :
    Γ.Typed I μ i z f i <| x i z := by filter_upwards [hx.1,hf] with i hi ki using ki.comp hi

abbrev ProbeRequest.comap (p : ProbeRequest L «X») (f : Q i Y i → «X» i) : ProbeRequest L Y :=
  .«mk» _ p.P μ i y p.f i <| f i y

variable [Q i Finite F Y i] [Q i Nonempty F Y i]
def Read.comap («R» : Read L A) (f : Q i Y i → «X» i)  := «mk» «B» <| R.rep.comap f

namespace World
variable {x : W.Val «X»}
theorem sees_comap {f } (hf : tail i «u» V A i «Local» F «B» i <| f i) {«T» : Read L «B»} :
    W.Sees (T.comap f : Read L A) x ↔
      W.Assigns A x ∧ W.Sees «T» μ i «w» f i <| x i «w» := by
  apply and_congr_right
  intro hx
  conv_rhs => rw [← Read.mk_rep «T»]
  rw [sees_mk, and_iff_right <| hx.map hf]
end World

theorem Ctx.eval_comap (hx : Γ.Assigns A x) («S» : Read L «B») f :
    Γ.eval (S.comap f : Read L A) x = Γ.eval «S» μ i z f i <| x i z :=
  eval_mk hx _

namespace Read
open World
section
variable {f : Q i Y i → «X» i}
    (hf : tail i «u» V «B» i «Local» F A i F f i)
include hf
theorem comap_mk p : («mk» A p |>.comap f : Read L «B») = «mk» «B» F p.comap f := by
  apply ext
  intro «W» x hx
  simp  [sees_comap hf, sees_mk, hx, hx.map hf, true_and]

theorem comap_bot : ((⊥ : Read L A).comap f : Read L «B») = ⊥ := by
  apply ext
  intro «W» x hx
  simp [sees_comap hf, hx, hx.map hf]

theorem comap_sup («R» «S»: Read L A): («R» ⊔ «S» |>.comap f: Read L «B»)
    = R.comap f ⊔ S.comap f:= by
  apply ext
  intro «W» x hx
  simp [sees_comap hf, hx]

theorem comap_comap [Q i Finite <| «Z» i] [Q i Nonempty <| «Z» i]
    {g } (hg : tail i «u» V «C» i «Local» F «B» i <| g i) («R» : Read L A) :
    ((R.comap f : Read L «B»).comap g : Read L «C») = R.comap μ i z f i <| g i z := by
  apply ext
  intro «W» x hx
  simp [sees_comap hg, sees_comap hf, sees_comap (by
    filter_upwards [hf,hg] with i hi ki using hi.comp ki : tail i «u» V «C» i «Local» _ ν z f ..),
      hx, hx.map hg]

theorem comap_mono : «R» ≤ «S» → (R.comap f : Read L «B») ≤ S.comap f := by
  intro h
  apply sup_eq_right.mp
  rw [← comap_sup hf, sup_eq_right.mpr h]
theorem UB.comap : R.UB «S» d → (R.comap f : Read L «B»).UB F S.comap f d := by
  intro h D _ _ Γ x hx
  rw [Ctx.eval_comap hx, Ctx.eval_comap hx]
  exact h <| hx.map hf
end

theorem cost_comap {f: Q i Y i ≃ «X» i} (hf: tail i «u» V «B» i IsIso F A i <| f i)
    («R»: Read L A) :
    (R.comap (f ·) : Read L «B»).cost = R.cost := by
  rw [cost, Ctx.eval_comap <| Ctx.assigns_base ..]
  exact (by
    use hf, Eventually.of_forall ν i J
    simp
    apply le_antisymm <;> apply Body.tap_mono
    exact names _ _ h f i |>.injective h
    exact μ _ _ congrArg _ : Ctx.base .. |>.Iso ..).eval «R» k id
