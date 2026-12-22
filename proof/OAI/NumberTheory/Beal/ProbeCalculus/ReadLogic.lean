module -- Revised for ShortFLT9, adapted from OpenAI.

public import OAI.NumberTheory.Beal.ProbeCalculus.SaturationWorld

import OAI.NumberTheory.Beal.Cone.Costs
import OAI.NumberTheory.Beal.Cone.Entropy
import OAI.NumberTheory.Beal.ProbeCalculus.SaturationSupplies

@[expose] public noncomputable section
namespace OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Cone Filter

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)} {C : ∀ i, Env (Z i)}
variable {I J K : Sector} {a b c : Plane} {s t : ι → Plane}
variable {D : ι → Type} [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
variable {H : ι → Type} [∀ i, Finite (H i)] [∀ i, Nonempty (H i)]
variable {Γ : Ctx L D} {Δ : Ctx L H}

section

/-- A raw demand. -/
structure ProbeRequest (L : Series u) (X : ι → Type) where
  Y : ι → Type
  [fin : ∀ i, Finite (Y i)] [grp : ∀ i, AddCommGroup (Y i)]
  P : Raw L Y
  f : ∀ i, X i → Y i

attribute [instance] ProbeRequest.fin ProbeRequest.grp

namespace ProbeRequest

def semantics (A : ∀ i, Env (X i)) (p : ProbeRequest L X) (W : World L) (x : W.Val X) : Prop :=
  W.Assigns A x ∧ W.Supplies p.P (fun i w => p.f i (x i w))

abbrev join (p q : ProbeRequest L X) : ProbeRequest L X :=
  ⟨_, p.P.prod q.P, fun i x => (p.f i x, q.f i x)⟩

abbrev empty (L : Series u) (X : ι → Type) : ProbeRequest L X :=
  ⟨(fun _ => Unit), Raw.tap 0, fun _ _ => ()⟩

end ProbeRequest

@[no_expose] def Read (L : Series u) {X : ι → Type} (A : ∀ i, Env (X i))
    [∀ i, Finite (X i)] [∀ i, Nonempty (X i)] : Type 1 :=
  ↥(Set.range (ProbeRequest.semantics (L := L) A))

variable [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
variable {R S : Read L A} {p q : ProbeRequest L X} {x x' : W.Val X}

@[no_expose] def World.Sees (W : World L) (R : Read L A) (x : W.Val X) : Prop := R.1 W x

namespace Read

@[no_expose] def mk (A : ∀ i, Env (X i)) (p : ProbeRequest L X) : Read L A := ⟨_,p,rfl⟩

@[no_expose] def rep (R : Read L A) : ProbeRequest L X := R.2.choose

@[simp] theorem mk_rep (R : Read L A) : mk A R.rep = R := Subtype.ext R.2.choose_spec

@[elab_as_elim, cases_eliminator] theorem ind {M : Read L A → Prop}
    (R : Read L A) (mk : ∀ p, M (mk A p)) : M R := by
  rw [← mk_rep R]
  apply mk

end Read

@[simp] theorem World.sees_mk :
    W.Sees (Read.mk A p) x ↔ W.Assigns A x ∧ W.Supplies p.P (fun i w => p.f i (x i w)) := Iff.rfl

theorem World.Sees.assigns (hx : W.Sees R x) : W.Assigns A x := by
  cases R
  exact (sees_mk.mp hx).1

theorem Read.ext (h : ∀ (W : World L) (x : W.Val X), W.Assigns A x →
    (W.Sees R x ↔ W.Sees S x)) : R = S := by
  apply Subtype.ext
  funext W x
  change W.Sees R x = W.Sees S x
  exact propext ⟨fun hx => (h W x hx.assigns).mp hx, fun hx => (h W x hx.assigns).mpr hx⟩

theorem World.sees_join :
    W.Sees (Read.mk A (p.join q)) x ↔
      W.Sees (Read.mk A p) x ∧ W.Sees (Read.mk A q) x := by
  simp only [sees_mk, ProbeRequest.join]
  rw [supplies_prod (x := fun i w => p.f i (x i w)) (y := fun i w => q.f i (x i w))]
  exact and_and_left

theorem World.sees_join_rep :
    W.Sees (Read.mk A (R.rep.join S.rep)) x ↔ W.Sees R x ∧ W.Sees S x := by
  rw [sees_join, Read.mk_rep, Read.mk_rep]

theorem World.sees_empty : W.Sees (Read.mk A (ProbeRequest.empty L X)) x ↔ W.Assigns A x := by
  rw [sees_mk, and_iff_left (supplies_const _ _ (fun _ => ()))]

namespace Read

@[no_expose] instance : SemilatticeSup (Read L A) where
  le R S := ∀ (W : World L) (x : W.Val X), W.Sees S x → W.Sees R x
  le_refl _ _ _ := id
  le_trans _ _ _ h k W x hx := h W x (k W x hx)
  le_antisymm _ _ h k := ext fun W x _ => ⟨k W x, h W x⟩
  sup R S := mk A (R.rep.join S.rep)
  le_sup_left _ _ _ _ hx := (World.sees_join_rep.mp hx).1
  le_sup_right _ _ _ _ hx := (World.sees_join_rep.mp hx).2
  sup_le _ _ _ h k W x hx := World.sees_join_rep.mpr ⟨h W x hx, k W x hx⟩

end Read

@[no_expose] instance : OrderBot (Read L A) where
  bot := Read.mk A (ProbeRequest.empty L X)
  bot_le _ _ _ hx := World.sees_empty.mpr hx.assigns

theorem Read.le_iff : R ≤ S ↔ ∀ (W : World L) (x : W.Val X), W.Sees S x → W.Sees R x := Iff.rfl

namespace World

theorem Sees.mono (hx : W.Sees S x) (h : R ≤ S) : W.Sees R x := Read.le_iff.mp h W x hx

@[simp] theorem sees_bot : W.Sees (⊥ : Read L A) x ↔ W.Assigns A x := sees_empty

@[simp] theorem sees_sup : W.Sees (R ⊔ S) x ↔ W.Sees R x ∧ W.Sees S x := sees_join_rep

theorem sees_finset_sup {κ : Type*} {d : Finset κ} {R : κ → Read L A} :
    W.Sees (d.sup R) x ↔ W.Assigns A x ∧ ∀ j ∈ d, W.Sees (R j) x := by
  classical
  induction d using Finset.induction with
  | empty => simp
  | @insert j d hj ih =>
    simpa only [Finset.sup_insert,sees_sup,ih,Finset.forall_mem_insert] using and_left_comm

end World

theorem Read.mk_empty : mk A (ProbeRequest.empty L X) = ⊥ := by rfl

theorem Read.mk_join : mk A (p.join q) = mk A p ⊔ mk A q :=
  ext fun _ _ _ => World.sees_join.trans World.sees_sup.symm

end

/-! ### Evaluation in a context -/

/-- Request a ticket. -/
abbrev Ctx.request (Γ : Ctx L D) (p : ProbeRequest L X) (x : ∀ i, D i → X i) :=
  Γ.att p.P (fun i z => p.f i (x i z))

abbrev Ctx.charge (Γ : Ctx L D) (p : ProbeRequest L X) (x : ∀ i, D i → X i) :=
  Γ.inc p.P (fun i z => p.f i (x i z))

abbrev Ctx.Fills (Γ : Ctx L D) (p : ProbeRequest L X) (x : ∀ i, D i → X i) :=
  Γ.Supplies p.P (fun i z => p.f i (x i z))

variable {p q : ProbeRequest L X}

theorem Ctx.request_ext (Γ : Ctx L D) (p : ProbeRequest L X) (x : ∀ i, D i → X i) :
    Γ.Ext (Γ.request p x) (fun _ => Prod.fst) := att_ext ..

variable [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
variable {R S T R' S' : Read L A} {d e : Asymptotic u}
variable {x : ∀ i, D i → X i}

/-- Evaluation. Canonical only on assignments. -/
def Ctx.eval (Γ : Ctx L D) (R : Read L A) (x : ∀ i, D i → X i) : Asymptotic u := Γ.charge R.rep x

theorem Read.mk_le_iff :
    mk A p ≤ mk A q ↔
      ∀ (D : ι → Type) [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
        (Γ : Ctx L D) (x : ∀ i, D i → X i), Γ.Assigns A x →
        Γ.Fills q x → Γ.Fills p x := by
  simp only [le_iff, World.sees_mk]
  constructor
  · intro h D _ _ Γ x hx hq
    exact World.generic_supplies.mp (h _ _ ⟨World.generic_assigns hx,
      World.generic_supplies (x := fun i z => q.f i (x i z)) |>.mpr hq⟩).2
  · exact fun h W x ⟨hx,hq⟩ => ⟨hx,hx.1.map p.f,(hx.2.and hq.2).mono fun _ hc => h _ _ _ hc.1 hc.2⟩

omit [∀ i, Finite (X i)] [∀ i, Nonempty (X i)] in
theorem Ctx.charge_le_add (hx : Γ.Assigns A x)
    (h : ∀ (D : ι → Type) [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
      (Γ : Ctx L D) (x : ∀ i, D i → X i), Γ.Assigns A x →
      Γ.Fills q x → Γ.charge p x ≤ d) :
    Γ.charge p x ≤ Γ.charge q x + d := by
  have k := h _ _ _ (hx.ext (Γ.request_ext q x)) (Γ.supplies_att q.P (fun i z => q.f i (x i z)))
  refine le_trans ?_ (add_le_add le_rfl k)
  rw [charge, request, inc_swap _ _ _ _ (fun i z => p.f i (x i z))]
  exact le_add_of_nonneg_right (inc_nonneg ..)

namespace Ctx

theorem charge_mono (hx : Γ.Assigns A x) (h : Read.mk A p ≤ Read.mk A q) :
    Γ.charge p x ≤ Γ.charge q x := by
  rw [← add_zero (Γ.charge q x)]
  exact charge_le_add hx fun _ _ _ _ _ hy k =>
    (Read.mk_le_iff.mp h _ _ _ hy k).inc.le

theorem eval_mk (hx : Γ.Assigns A x) (p : ProbeRequest L X) :
    Γ.eval (Read.mk A p) x = Γ.charge p x :=
  le_antisymm (charge_mono hx (Read.mk_rep _).le) (charge_mono hx (Read.mk_rep _).ge)

theorem eval_mono (hx : Γ.Assigns A x) (h : R ≤ S) : Γ.eval R x ≤ Γ.eval S x :=
  charge_mono hx (by simpa)

theorem eval_nonneg (Γ : Ctx L D) (R : Read L A) (x : ∀ i, D i → X i) : 0 ≤ Γ.eval R x :=
  inc_nonneg ..

theorem eval_bot (hx : Γ.Assigns A x) : Γ.eval (⊥ : Read L A) x = 0 := by
  rw [← Read.mk_empty, eval_mk hx]
  exact (supplies_const _ _ (fun _ => ())).inc

/-- Evaluate the sup by requesting the first ticket. -/
theorem eval_mk_sup (hx : Γ.Assigns A x) (p : ProbeRequest L X) (S : Read L A) :
    Γ.eval (Read.mk A p ⊔ S) x =
      Γ.charge p x + (Γ.request p x).eval S (fun i z => x i z.1) := by
  cases S
  rw [← Read.mk_join, eval_mk hx, eval_mk (hx.ext (Γ.request_ext p x))]
  exact inc_prod ..

end Ctx

theorem Ctx.eval_sup (hx : Γ.Assigns A x) (R S : Read L A) :
    Γ.eval (R ⊔ S) x =
      Γ.eval R x + (Γ.request R.rep x).eval S (fun i z => x i z.1) := by
  simpa [eval] using eval_mk_sup hx R.rep S

theorem Read.le_of_eval (h : ∀ (D : ι → Type)
    [∀ i, Finite (D i)] [∀ i, Nonempty (D i)] (Γ : Ctx L D) (x : ∀ i, D i → X i), Γ.Assigns A x →
    Γ.eval S x = 0 → Γ.eval R x ≤ 0) :
    R ≤ S := by
  rw [← mk_rep R, ← mk_rep S, mk_le_iff]
  intro D _ _ Γ x hx k D' _ _ Δ f e
  exact le_antisymm (h _ _ _ (hx.ext e) (k.ext e).inc) (Δ.eval_nonneg R _)

theorem Ctx.Iso.eval {f : ∀ i, H i ≃ D i} (h : Γ.Iso Δ f) (R : Read L A) (x : ∀ i, D i → X i) :
    Δ.eval R (fun i z => x i (f i z)) = Γ.eval R x := h.inc R.rep.P (fun i z => R.rep.f i (x i z))

/-! ### Cost and upper bounds -/

namespace Ctx

/-- The base context: the letter tapped at zero. -/
@[simps] def base (L : Series u) (A : ∀ i, Env (X i)) : Ctx L X where
  A := A
  b i := Body.tap (L.lab i) 0 id
  sep := Eventually.of_forall fun _ => Body.sep_tap _

theorem price_base (L : Series u) (A : ∀ i, Env (X i)) : (base L A).price = 0 := by
  simp [price, Costs.cost_tap_zero, Asymptotic.mk_const]

theorem assigns_base (L : Series u) (A : ∀ i, Env (X i)) : (base L A).Assigns A (fun _ => id) :=
  ⟨Eventually.of_forall fun _ => Env.local_id,
    at_body (Eventually.of_forall fun _ => by simp)⟩

end Ctx

namespace Read

def cost (R : Read L A) : Asymptotic u := (Ctx.base L A).eval R (fun _ => id)

def UB (R S : Read L A) (d : Asymptotic u) : Prop :=
  ∀ ⦃D : ι → Type⦄ [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
    ⦃Γ : Ctx L D⦄ ⦃x : ∀ i, D i → X i⦄,
    Γ.Assigns A x → Γ.eval R x ≤ Γ.eval S x + d

def Bound (R S : Read L A) (d : Asymptotic u) : Prop := ∀ T, (R ⊔ T).cost ≤ (S ⊔ T).cost + d

@[simp] theorem cost_bot : (⊥ : Read L A).cost = 0 := Ctx.eval_bot (Ctx.assigns_base ..)

theorem cost_mono (h : R ≤ S) : R.cost ≤ S.cost := Ctx.eval_mono (Ctx.assigns_base ..) h

theorem cost_nonneg (R : Read L A) : 0 ≤ R.cost := Ctx.eval_nonneg ..

theorem le_iff_ub_zero : R ≤ S ↔ R.UB S 0 :=
  ⟨fun h _ _ _ _ _ hx => by simpa using Ctx.eval_mono hx h,
   fun h => le_of_eval fun _ _ _ _ _ hx k => by simpa only [k, add_zero] using h hx⟩

theorem UB.cost (h : R.UB S d) : R.cost ≤ S.cost + d := h (Ctx.assigns_base ..)

theorem ub_zero (h : R ≤ S) : R.UB S 0 := le_iff_ub_zero.mp h

theorem ub_refl (R : Read L A) : R.UB R 0 := ub_zero le_rfl

theorem UB.trans (h : R.UB S d) (k : S.UB T e) : R.UB T (d+e) := by
  intro D _ _ Γ x hx
  rw [add_comm d, ← add_assoc]
  exact (h hx).trans (add_le_add (k hx) le_rfl)

theorem UB.mono (h : R.UB S d) (hr : R' ≤ R) (hs : S ≤ S') : R'.UB S' d := by
  simpa using (ub_zero hr).trans (h.trans (ub_zero hs))

theorem UB.weaken (h : R.UB S d) (hd : d ≤ e) : R.UB S e :=
  fun _ _ _ _ _ hx => (h hx).trans (add_le_add le_rfl hd)

theorem UB.sup_left (h : R.UB S d) (T : Read L A) : (T ⊔ R).UB (T ⊔ S) d := by
  intro D _ _ Γ x hx
  rw [Ctx.eval_sup hx, Ctx.eval_sup hx, add_assoc]
  exact add_le_add le_rfl (h (hx.ext (Γ.request_ext T.rep x)))

theorem UB.sup_right (h : R.UB S d) (T : Read L A) : (R ⊔ T).UB (S ⊔ T) d := by
  rw [sup_comm R, sup_comm S]
  exact h.sup_left T

theorem UB.sup (h : R.UB S d) (k : R'.UB S' e) : (R ⊔ R').UB (S ⊔ S') (d+e) :=
  (h.sup_right _).trans (k.sup_left _)

theorem ub_of_approx (h : ∀ ε : ℝ, 0 < ε → R.UB S (d + Asymptotic.const u ε)) : R.UB S d := by
  intro D _ _ Γ x hx
  refine Asymptotic.le_of_forall_le_add_const fun ε hε => ?_
  rw [add_assoc]
  exact h ε hε hx

theorem ub_finset_sup {κ : Type*} {d : Finset κ} {R S : κ → Read L A} {e : κ → Asymptotic u}
    (h : ∀ j ∈ d, (R j).UB (S j) (e j)) : (d.sup R).UB (d.sup S) (d.sum e) := by
  classical
  induction d using Finset.induction with
  | empty => simpa using ub_refl (⊥ : Read L A)
  | @insert j d hj ih =>
    rw [Finset.sup_insert, Finset.sup_insert, Finset.sum_insert hj]
    exact (h j (by simp)).sup (ih fun k hk => h k (by simp [hk]))

theorem UB.bound (h : R.UB S d) : R.Bound S d := fun T => (h.sup_right T).cost

theorem Bound.cost (h : R.Bound S d) : R.cost ≤ S.cost + d := by simpa using h ⊥

theorem bound_zero (h : R ≤ S) : R.Bound S 0 := (ub_zero h).bound

theorem bound_refl (R : Read L A) : R.Bound R 0 := bound_zero le_rfl

theorem Bound.trans (h : R.Bound S d) (k : S.Bound T e) : R.Bound T (d+e) := by
  intro U
  rw [add_comm d, ← add_assoc]
  exact (h U).trans (add_le_add (k U) le_rfl)

theorem Bound.mono (h : R.Bound S d) (hr : R' ≤ R) (hs : S ≤ S') : R'.Bound S' d := by
  simpa using (bound_zero hr).trans (h.trans (bound_zero hs))

theorem Bound.weaken (h : R.Bound S d) (hd : d ≤ e) : R.Bound S e :=
  fun T => (h T).trans (add_le_add le_rfl hd)

theorem Bound.sup_right (h : R.Bound S d) (T : Read L A) : (R ⊔ T).Bound (S ⊔ T) d := by
  intro U
  rw [sup_assoc, sup_assoc]
  exact h _

theorem Bound.sup_left (h : R.Bound S d) (T : Read L A) : (T ⊔ R).Bound (T ⊔ S) d := by
  rw [sup_comm T R, sup_comm T S]
  exact h.sup_right T

theorem bound_finset_sup {κ : Type*} {d : Finset κ} {R S : κ → Read L A} {e : κ → Asymptotic u}
    (h : ∀ j ∈ d, (R j).Bound (S j) (e j)) : (d.sup R).Bound (d.sup S) (d.sum e) := by
  classical
  induction d using Finset.induction with
  | empty => simpa using bound_refl (⊥ : Read L A)
  | @insert j d hj ih =>
    rw [Finset.sup_insert, Finset.sup_insert, Finset.sum_insert hj]
    exact ((h j (by simp)).sup_right _).trans ((ih fun k hk => h k (by simp [hk])).sup_left _)

end Read

/-! ### Pullback of a read -/

omit [∀ i, Finite (X i)] [∀ i, Nonempty (X i)] in
theorem Ctx.Assigns.map {x : ∀ i, D i → X i} (hx : Γ.Assigns A x)
    {f : ∀ i, X i → Y i} (hf : ∀ᶠ i in u, (A i).Local (B i) (f i)) :
    Γ.Assigns B (fun i z => f i (x i z)) := by
  refine ⟨?_, hx.2.map f⟩
  filter_upwards [hx.1,hf] with i hi ki using ki.comp hi

omit [∀ i, Finite (X i)] [∀ i, Nonempty (X i)] in
theorem Ctx.Assigns.typed {x : ∀ i, D i → X i} (hx : Γ.Assigns A x)
    {f : ∀ i, X i → Y i} (hf : ∀ᶠ i in u, (A i).Typed I (f i)) :
    Γ.Typed I (fun i z => f i (x i z)) := by filter_upwards [hx.1,hf] with i hi ki using ki.comp hi

abbrev ProbeRequest.comap (p : ProbeRequest L X) (f : ∀ i, Y i → X i) : ProbeRequest L Y :=
  ⟨_, p.P, fun i y => p.f i (f i y)⟩

variable [∀ i, Finite (Y i)] [∀ i, Nonempty (Y i)]

@[no_expose] def Read.comap (R : Read L A) (f : ∀ i, Y i → X i) : Read L B := mk B (R.rep.comap f)

namespace World

variable {x : W.Val X}

theorem sees_comap {f : ∀ i, X i → Y i} (hf : ∀ᶠ i in u, (A i).Local (B i) (f i)) {T : Read L B} :
    W.Sees (T.comap f : Read L A) x ↔
      W.Assigns A x ∧ W.Sees T (fun i w => f i (x i w)) := by
  rw [Read.comap, sees_mk]
  refine and_congr_right fun hx => ?_
  conv_rhs => rw [← Read.mk_rep T]
  rw [sees_mk, and_iff_right (hx.map hf)]

end World

theorem Ctx.eval_comap (hx : Γ.Assigns A x) (S : Read L B) (f : ∀ i, X i → Y i) :
    Γ.eval (S.comap f : Read L A) x = Γ.eval S (fun i z => f i (x i z)) :=
  eval_mk hx (S.rep.comap f)

namespace Read
open World

section

variable {f : ∀ i, Y i → X i}
    (hf : ∀ᶠ i in u, (B i).Local (A i) (f i))
include hf

theorem comap_mk (p : ProbeRequest L X) : ((mk A p).comap f : Read L B) = mk B (p.comap f) := by
  refine ext fun W x hx => ?_
  simp only [sees_comap hf, sees_mk, hx, hx.map hf, true_and]

theorem comap_bot : ((⊥ : Read L A).comap f : Read L B) = ⊥ := by
  refine ext fun W x hx => ?_
  simp [sees_comap hf, hx, hx.map hf]

theorem comap_sup (R S : Read L A) : ((R ⊔ S).comap f : Read L B) = R.comap f ⊔ S.comap f := by
  refine ext fun W x hx => ?_
  simp [sees_comap hf, hx]

theorem comap_comap [∀ i, Finite (Z i)] [∀ i, Nonempty (Z i)]
    {g : ∀ i, Z i → Y i} (hg : ∀ᶠ i in u, (C i).Local (B i) (g i)) (R : Read L A) :
    ((R.comap f : Read L B).comap g : Read L C) = R.comap (fun i z => f i (g i z)) := by
  have h : ∀ᶠ i in u, (C i).Local (A i) (fun z => f i (g i z)) := by
    filter_upwards [hf,hg] with i hi ki using hi.comp ki
  refine ext fun W x hx => ?_
  simp [sees_comap hg, sees_comap hf, sees_comap h, hx, hx.map hg]

theorem comap_mono (h : R ≤ S) : (R.comap f : Read L B) ≤ S.comap f :=
  sup_eq_right.mp (by rw [← comap_sup hf, sup_eq_right.mpr h])

theorem UB.comap (h : R.UB S d) : (R.comap f : Read L B).UB (S.comap f) d := by
  intro D _ _ Γ x hx
  rw [Ctx.eval_comap hx, Ctx.eval_comap hx]
  exact h (hx.map hf)

end

theorem cost_comap {f : ∀ i, Y i ≃ X i} (hf : ∀ᶠ i in u, (B i).IsIso (A i) (f i)) (R : Read L A) :
    (R.comap (fun i => f i) : Read L B).cost = R.cost := by
  have he : (Ctx.base L A).Iso (Ctx.base L B) f := by
    refine ⟨hf, Eventually.of_forall fun i => ?_⟩
    rw [Ctx.base_b, Ctx.base_b, Body.comap_tap]
    apply le_antisymm <;> apply Body.tap_mono
    · exact fun _ _ h => (f i).injective h
    · exact fun _ _ h => congrArg (f i) h
  rw [cost, cost, Ctx.eval_comap (Ctx.assigns_base ..)]
  exact he.eval R (fun _ => id)

end Read

end OAI.NumberTheory.Beal.ProbeCalculus
