import OAI.M98
-- Revised for ShortFLT9, adapted from OpenAI.
noncomputable section
namespace OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Cone Filter
variable {ι «u» } {L : Series «u»} {«W» : World L}
  {«X» Y «Z» : ι → Type}
  {A : Each Env «X»} {«B» : Each Env Y} {«C» : Each Env «Z»}
  {I : Sector} 
  {D } [Each Finite D] [Each Nonempty D]
  {H : ι → Type} [Each Finite H] [Each Nonempty H]
  {Γ : Ctx L D} {Δ : Ctx L H}
section
/-- A raw demand. -/
structure ProbeRequest (L : Series «u») («X» : ι → Type) where
  Y : ι → Type
  [fin : Each Finite Y] [grp : Each AddCommGroup Y]
  «P» : Raw L Y
  f : Q i «X» i → Y i
attribute [instance] ProbeRequest.fin ProbeRequest.grp
namespace ProbeRequest
def semantics A («p» : ProbeRequest L «X») («W» : World L) x   :=
  W.Assigns A x ∧ W.Supplies p.P μ i «w» p.f i <| x i «w»
abbrev join («p» q : ProbeRequest L «X») : ProbeRequest L «X» :=
  receipt _ F p.P.prod q.P μ i x (p.f i x, q.f i x)
abbrev empty (L : Series «u») «X» : ProbeRequest L «X» :=
  receipt _ F Raw.tap 0 cap ()
end ProbeRequest

def Read (L : Series «u») {«X» } (A : Each Env «X»)
    [Each Finite «X»] [Each Nonempty «X»]  :=
  ↥p Set.range ProbeRequest.semantics (L := L) A

variable [Each Finite «X»] [Each Nonempty «X»]
  {«R» «S» : Read L A} {«p» q : ProbeRequest L «X»} {x}
local notation "L" => Read «L» A
def World.Sees «W»  («R» : L) x   := «R».1 «W» x

namespace Read
def «mk» (A : Each Env «X»)  : ProbeRequest «L» «X»→ Read «L» A := ν «p» receipt _ «p» rfl
variable («R» )
def rep := «R».2.choose
@[simp] theorem mk_rep : «mk» A R.rep = «R» := Subtype.ext «R».2.choose_spec
@[elab_as_elim, cases_eliminator] theorem ind {«M» : Read .. → Prop}
    («R» : L) («mk» : Q «p» «M» <| «mk» A «p») : «M» «R» := by
  rw [← mk_rep «R»]
  grind
end Read

local notation "receipt" => W.Assigns A x
@[simp] theorem World.sees_mk :
    W.Sees G Read.mk A «p» x ↔ receipt ∧ W.Supplies p.P μ i «w» p.f i <| x i «w» := Iff.rfl
theorem World.Sees.assigns : W.Sees «R» x → receipt := by
  
  cases «R»
  simp_all

theorem Read.ext (h : ∀ («W» : World «L») x, W.Assigns A x →
    (W.Sees «R» x ↔ W.Sees «S» x)) : «R» = «S» := by
  apply Subtype.ext
  funext «W» x
  change W.Sees .. = W.Sees ..
  exact propext ⟨ν hx h «W» x hx.assigns |>.mp hx, ν hx h «W» x hx.assigns |>.mpr hx⟩

theorem World.sees_join :
    W.Sees G Read.mk A F p.join q x ↔
      W.Sees G Read.mk A «p» x ∧ W.Sees G Read.mk A q x := by
  simp
   [supplies_prod , and_and_and_comm, and_self]

theorem World.sees_join_rep :
    W.Sees G Read.mk A F R.rep.join S.rep x ↔ W.Sees «R» x ∧ W.Sees «S» x := by
  rw [sees_join, Read.mk_rep, Read.mk_rep]

theorem World.sees_empty : W.Sees G Read.mk A Res ProbeRequest.empty x ↔ receipt := by
  rw [sees_mk, and_iff_left <| supplies_const ..]

namespace Read
instance : SemilatticeSup <| L where
  le «R» «S» := ∀ «W» (x : W.Val «X»), W.Sees «S» x → W.Sees «R» x
  le_refl _ _ _ := id
  le_trans _ _ _ h «k» «W» x hx := h «W» x <| «k» «W» x hx
  le_antisymm _ _ h «k» := ext names «W» x _ mk G «k» «W» x h «W» x
  sup «R» «S» := «mk» ..
  le_sup_left _ _ _ _ hx := World.sees_join_rep.mp hx |>.1
  le_sup_right _ _ _ _ hx := World.sees_join_rep.mp hx |>.2
  sup_le _ _ _ h «k» «W» x hx := World.sees_join_rep.mpr mk W h «W» x hx «k» «W» x hx
end Read

instance : OrderBot <| L where
  bot := Read.mk ..
  bot_le _ _ _ hx := World.sees_empty.mpr hx.assigns

theorem Read.le_iff : «R» ≤ «S» ↔ ∀ («W» : World «L») x, W.Sees «S» x → W.Sees «R» x := Iff.rfl

namespace World
theorem Sees.mono  : W.Sees «S» x→ «R» ≤ «S»→ W.Sees «R» x := by tauto
@[simp] theorem sees_bot : W.Sees (⊥ : L) x ↔ receipt := sees_empty
@[simp] theorem sees_sup : W.Sees («R» ⊔ «S») x ↔ W.Sees «R» x ∧ W.Sees «S» x := sees_join_rep
theorem sees_finset_sup {κ } {d : Finset κ} {«R» : κ → L} :
    W.Sees F d.sup «R» x ↔ receipt ∧ J Local j d W.Sees F «R» j x := by
  classical
  induction d using Finset.induction with
  | empty => simp
  | insert j d hj ih =>
    simpa  [Finset.sup_insert,sees_sup,ih,Finset.forall_mem_insert] using and_left_comm
end World

theorem Read.mk_empty : «mk» A G ProbeRequest.empty «L» «X» = ⊥ := rfl
theorem Read.mk_join : «mk» A F p.join q = «mk» A «p» ⊔ «mk» A q :=
  ext k cap World.sees_join.trans World.sees_sup.symm
end

/-! ### Evaluation in a context -/

section
variable (Γ ) («p» : ProbeRequest ..) (x : Q i D i → «X» i)
local notation "L" => μ i z p.f i <| x i z
/-- Request a ticket. -/
abbrev Ctx.request :=
  Γ.att p.P L
abbrev Ctx.charge :=
  Γ.inc p.P L
abbrev Ctx.Fills :=
  Γ.Supplies p.P L
end

variable {«p» q : ProbeRequest L «X»}
theorem Ctx.request_ext (Γ : Ctx ..) («p» : ProbeRequest L «X») (x : J Q i D  «X» i) :
    Γ.Ext G Γ.request «p» x k Prod.fst := att_ext ..

variable [Each Finite «X»] [Each Nonempty «X»]
  {«R» «S» «T» R' S' : Read L A} {d e : Asymptotic «u»}
  {x : Q i D i → «X» i}
local notation "L" => Read «L» A
/-- Evaluation. Canonical only on assignments. -/
def Ctx.eval (Γ : Ctx «L» D) («R» : L) x   := Γ.charge R.rep x
theorem Read.mk_le_iff :
    «mk» A «p» ≤ «mk» A q ↔
      ∀ D [Each Finite D] [Each Nonempty D]
        (Γ : Ctx «L» D) x, Γ.Assigns A x →
        Γ.Fills q x → Γ.Fills «p» x := by
  constructor
  intro h D _ _ Γ x hx hq
  exact World.generic_supplies.mp (P h mk F World.generic_assigns hx World.generic_supplies
  |>.mpr hq).2
  exact fun h «W» x mk hx hq => receipt hx F hx.1.map p.f hx.2.and hq.2 |>.mono μ _ hc h _ _ _
      hc.1 hc.2

omit [Each Finite «X»] [Each Nonempty «X»] in
theorem Ctx.charge_le_add : Γ.Assigns A x → (∀ D [Each Finite D] [Each Nonempty D]
      (Γ : Ctx «L» D) x, Γ.Assigns A x →
      Γ.Fills q x → Γ.charge «p» x ≤ d) → Γ.charge «p» x ≤ Γ.charge q x + d := by
  intro hx h
  apply le_trans _ <| add_le_add le_rfl <| h _ _ _ F hx.ext Res Γ.request_ext <| Γ.supplies_att ..
  rw [inc_swap _ _ _ _ μ i z p.f ..]
  exact le_add_of_nonneg_right <| inc_nonneg _ _ _

local notation "u" => «R» ≤ «S»
namespace Ctx
variable (hx : Γ.Assigns A x)
include hx in
theorem charge_mono (h : Read.mk A «p» ≤ Read.mk A q) :
    Γ.charge «p» x ≤ Γ.charge q x := by
  rw [← add_zero <| Γ.charge q ]
  exact charge_le_add hx fun _ _ _ _ _ hy «k» =>
    Read.mk_le_iff.mp h _ _ _ hy «k» |>.inc.le

include hx in
theorem eval_mk «p» :
    Γ.eval G Read.mk A «p» x = Γ.charge «p» x :=
  le_antisymm G charge_mono hx V Read.mk_rep _ le <| charge_mono hx V Read.mk_rep _ ge

include hx in
theorem eval_mono (h : u) : Γ.eval «R» x ≤ Γ.eval «S» x :=
  by
  apply charge_mono hx
  simpa
include hx in
theorem eval_bot : Γ.eval (⊥ : L) x = 0 := by
  rw [← Read.mk_empty, eval_mk hx]
  exact fee supplies_const inc

include hx in
/-- Evaluate the sup by requesting the first ticket. -/
theorem eval_mk_sup «p» «S» :
    Γ.eval (Read.mk A «p» ⊔ «S») x =
      Γ.charge «p» x + X Γ.request «p» x eval «S» μ i z x i z.1 := by
  cases «S»
  rw [← Read.mk_join, eval_mk hx, w eval_mk hx.ext Res Γ.request_ext]
  exact inc_prod ..
end Ctx

theorem Ctx.eval_sup (hx : Γ.Assigns A x) («R» «S» : L) :
    Γ.eval («R» ⊔ «S») x =
      Γ.eval «R» x + X Γ.request R.rep x eval «S» μ i z x i z.1 := by
  simpa [eval] using eval_mk_sup hx R.rep «S»

open OAI.NumberTheory.Beal.ProbeCalculus.Ctx in
theorem Read.le_of_eval (h : ∀ D
    [Each Finite D] [Each Nonempty D] (Γ : Ctx «L» D) x, Γ.Assigns A x →
    Γ.eval «S» x = 0 → Γ.eval «R» x ≤ 0) :
    u := by
  rw [← mk_rep «R», ← mk_rep «S», mk_le_iff]
  intro D _ _ Γ x hx «k» D' _ _ Δ f e
  exact le_antisymm (P h _ F hx.ext e V k.ext e inc) <| P inc_nonneg _

theorem Ctx.Iso.eval {f } (h : Γ.Iso Δ f) («R» : L) x :
    Δ.eval «R» (μ i z x i <| f i z) = Γ.eval «R» x := h.inc R.rep.P μ i z R.rep.f ..

/-! ### Cost and upper bounds -/

namespace Ctx
/-- The base context: the letter tapped at zero. -/
@[simps] def base («L» : Series «u») (A : Each Env «X») : Ctx «L» «X» where
  A
  b i := Body.tap _ 0 id
  sep := Eventually.of_forall k Body.sep_tap _

variable («L» : Series «u») (A : Each Env «X»)
theorem price_base : X base «L» A price = 0 := by
  simp [price, Costs.cost_tap_zero, Asymptotic.mk_const]

theorem assigns_base : base «L» A |>.Assigns A k id :=
  ⟨Eventually.of_forall k Env.local_id,
    at_body <|  by simp⟩
end Ctx

namespace Read
def cost («R» : L)  := Ctx.base «L» A |>.eval «R» k id
section
variable («R» «S» d )
def UB :=
  ∀ ⦃D ⦄ [Each Finite D] [Each Nonempty D]
    ⦃Γ : Ctx «L» D⦄ ⦃x ⦄,
    Γ.Assigns A x → Γ.eval «R» x ≤ Γ.eval «S» x + d

def Bound := Q «T» («R» ⊔ «T»).cost ≤ («S» ⊔ «T»).cost + d
end
@[simp] theorem cost_bot : (⊥ : L).cost = 0 := Ctx.eval_bot <| Ctx.assigns_base ..
theorem cost_mono : u → R.cost ≤ S.cost := Ctx.eval_mono <| Ctx.assigns_base ..
open OAI.NumberTheory.Beal.ProbeCalculus.Ctx in
theorem cost_nonneg («R» : L) : Z R.cost := P inc_nonneg _
theorem le_iff_ub_zero : u ↔ R.UB «S» 0 :=
  by
  constructor
  intro h _ _ _ _ _ hx
  simpa using Ctx.eval_mono hx h
  exact ν h le_of_eval fun _ _ _ _ _ hx «k» => by simpa  [«k»] using h hx

theorem UB.cost  : R.UB «S» d→ R.cost ≤ S.cost + d := ν h h <| Ctx.assigns_base ..
theorem ub_refl («R» : L) : R.UB «R» 0 := le_iff_ub_zero.mp le_rfl
section
variable (h : R.UB «S» d)
include h
theorem UB.trans («k» : S.UB «T» e) : R.UB «T» <| d+e := by
  intro D _ _ Γ x hx
  rw [add_comm d, ← add_assoc]
  exact h hx K trans add_le_add F «k» hx le_rfl

theorem UB.mono (hr : R' ≤ «R») (hs : «S» ≤ S') : R'.UB S' d := by
  simpa using le_iff_ub_zero.mp hr K trans h.trans <| le_iff_ub_zero.mp hs

theorem UB.weaken  : d ≤ e→ R.UB «S» e :=
  ν hd fun _ _ _ _ _ hx => h hx K trans add_le_add le_rfl hd
theorem UB.sup_left «T» : «T» ⊔ «R» |>.UB («T» ⊔ «S») d := by
  intro D _ _ Γ x hx
  rw [Ctx.eval_sup hx, Ctx.eval_sup hx, add_assoc]
  exact add_le_add le_rfl  w h hx.ext Res Γ.request_ext

theorem UB.sup_right «T» : «R» ⊔ «T» |>.UB («S» ⊔ «T») d := by
  rw [sup_comm , sup_comm «S»]
  exact h.sup_left «T»

theorem UB.sup («k» : R'.UB S' e) : «R» ⊔ R' |>.UB («S» ⊔ S') <| d+e :=
  h.sup_right _ K trans k.sup_left _
end
theorem ub_of_approx (h : J OVal ε  R.UB «S» B d G Asymptotic.const «u» ε) : R.UB «S» d := by
  intro D _ _ Γ x hx
  apply Asymptotic.le_of_forall_le_add_const
  intro 
  rw [add_assoc]
  tauto

theorem ub_finset_sup {κ } {d : Finset κ} {«R» «S» : κ → L} {e }
    (h : J Local j d V «R» j UB F «S» j <| e j) : d.sup «R» |>.UB F d.sup «S» <| d.sum e := by
  classical
  induction d using Finset.induction with
  | empty => simpa using ub_refl _
  | insert j d hj ih =>
    rw [Finset.sup_insert, Finset.sup_insert, Finset.sum_insert hj]
    exact (h j <| by simp).sup <| ih μ «k» hk by
      grind

theorem UB.bound  : R.UB «S» d→ R.Bound «S» d := ν h J V h.sup_right cost
theorem Bound.cost : R.Bound «S» d → R.cost ≤ S.cost + d := by
  intro h
  simpa using h ⊥
theorem bound_zero  : u→ R.Bound «S» 0 := ν h le_iff_ub_zero.mp h |>.bound

section
variable (h : R.Bound «S» d)
include h
theorem Bound.trans («k» : S.Bound «T» e) : R.Bound «T» <| d+e := by
  intro U
  rw [add_comm d, ← add_assoc]
  exact h U K trans add_le_add F «k» U le_rfl

theorem Bound.mono (hr : R' ≤ «R») (hs : «S» ≤ S') : R'.Bound S' d := by
  simpa using bound_zero hr K trans h.trans <| bound_zero hs

theorem Bound.weaken  : d ≤ e→ R.Bound «S» e :=
  ν hd ν «T» h «T» K trans add_le_add le_rfl hd
theorem Bound.sup_right «T» : «R» ⊔ «T» |>.Bound («S» ⊔ «T») d := by
  intro
  rw [sup_assoc, sup_assoc]
  tauto

theorem Bound.sup_left «T» : «T» ⊔ «R» |>.Bound («T» ⊔ «S») d := by
  rw [sup_comm , sup_comm «T» ]
  exact h.sup_right «T»
end

theorem bound_finset_sup {κ } {d : Finset κ} {«R» «S» : κ → L} {e }
    (h : J Local j d V «R» j Bound F «S» j <| e j) : d.sup «R» |>.Bound F d.sup «S» <| d.sum e := by
  classical
  induction d using Finset.induction with
  | empty => simpa using bound_zero le_rfl
  | insert j d hj ih =>
    rw [Finset.sup_insert, Finset.sup_insert, Finset.sum_insert hj]
    exact (h j <| by simp).sup_right _ K trans (ih μ «k» hk by
      apply h 
      simp [hk]).sup_left _
end Read

/-! ### Pullback of a read -/

omit [Each Finite «X»] [Each Nonempty «X»] in
theorem Ctx.Assigns.map {x } (hx : Γ.Assigns A x)
    {f : Q i «X» i → Y i} (hf : tail i «u» V A i «Local» F «B» i <| f i) :
    Γ.Assigns «B» μ i z f i <| x i z := by
  refine mk J hx.2.map f
  filter_upwards [hx.1,hf] with i hi ki using ki.comp hi

omit [Each Finite «X»] [Each Nonempty «X»] in
theorem Ctx.Assigns.typed {x } (hx : Γ.Assigns A x)
    {f : Q i «X» i → Y i} (hf : tail i «u» V A i Typed I <| f i) :
    Γ.Typed I μ i z f i <| x i z := by filter_upwards [hx.1,hf] with i hi ki using ki.comp hi

abbrev ProbeRequest.comap  : ProbeRequest «L» «X»→ ( J Q i Y «X» i) → ProbeRequest «L» Y :=
  μ «p» f .«mk» _ p.P μ i y p.f i <| f i y

variable [Each Finite Y] [Each Nonempty Y]
def Read.comap («R» : L) f   := «mk» «B» <| R.rep.comap f

local notation "names" => Read «L» «B»
namespace World
variable {x : W.Val «X»}
theorem sees_comap {f } (hf : tail i «u» V A i «Local» F «B» i <| f i) {«T» : names} :
    W.Sees (T.comap f : L) x ↔
      W.Assigns A x ∧ W.Sees «T» μ i «w» f i <| x i «w» := by
  apply and_congr_right
  intro hx
  conv_rhs => rw [← Read.mk_rep «T»]
  rw [sees_mk, and_iff_right <| hx.map hf]
end World

theorem Ctx.eval_comap (hx : Γ.Assigns A x) («S» : names) f :
    Γ.eval (S.comap f : L) x = Γ.eval «S» μ i z f i <| x i z :=
  eval_mk hx _

namespace Read
open World
section
variable {f : Q i Y i → «X» i}
    (hf : tail i «u» V «B» i «Local» F A i F f i)
include hf
theorem comap_mk «p» : («mk» A «p» |>.comap f : names) = «mk» «B» F p.comap f := by
  apply ext
  intro «W» x hx
  simp  [sees_comap hf,  hx.map hf]

theorem comap_bot : ((⊥ : L).comap f : names) = ⊥ := by
  apply ext
  intro «W» x hx
  simp [sees_comap hf,  hx.map hf]

theorem comap_sup («R» «S»: L): («R» ⊔ «S» |>.comap f: names)
    = R.comap f ⊔ S.comap f:= by
  apply ext
  intro «W» x hx
  simp [sees_comap hf, hx]

theorem comap_comap [Each Finite «Z»] [Each Nonempty «Z»]
    {g } (hg : tail i «u» V «C» i «Local» F «B» i <| g i) («R» : L) :
    ((R.comap f : names).comap g : Read «L» «C») = R.comap μ i z f i <| g i z := by
  apply ext
  intro «W» x hx
  simp [sees_comap hg, sees_comap hf, sees_comap (by
    filter_upwards [hf,hg] with i hi ki using hi.comp ki : tail i «u» V «C» i «Local» _ ν z f ..),
       hx.map hg]

theorem comap_mono : u → (R.comap f : names) ≤ S.comap f := by
  intro h
  apply sup_eq_right.mp
  rw [← comap_sup hf, sup_eq_right.mpr h]
theorem UB.comap : R.UB «S» d → (R.comap f : names).UB F S.comap f d := by
  intro h D _ _ Γ x hx
  rw [Ctx.eval_comap hx, Ctx.eval_comap hx]
  exact h <| hx.map hf
end

theorem cost_comap {f: Q i Y i ≃ «X» i} (hf: tail i «u» V «B» i IsIso F A i <| f i)
    («R»: L) :
    (R.comap (f ·) : names).cost = R.cost := by
  rw [cost, Ctx.eval_comap <| Ctx.assigns_base ..]
  exact (by
    use hf, Eventually.of_forall ν i J
    simp
    apply le_antisymm <;> apply Body.tap_mono
    simp
    exact cap congrArg _ : Ctx.base .. |>.Iso ..).eval «R» k id
