module -- Revised for ShortFLT9, adapted from OpenAI.

public import OAI.NumberTheory.Beal.ProbeCalculus.ReadLogic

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

abbrev grid (x : ∀ i, D i → X i) (y : ∀ i, H i → Y i) (i) (z : D i × H i) := (x i z.1, y i z.2)

theorem Ctx.Assigns.prod {x : ∀ i, D i → X i} {y : ∀ i, H i → Y i}
    (hx : Γ.Assigns A x) (hy : Δ.Assigns B y) :
    (Γ.prod Δ).Assigns (fun i => (A i).prod (B i)) (grid x y) := by
  refine ⟨?_, (hx.2.ext (Γ.prod_ext_left Δ)).pair (hy.2.ext (Γ.prod_ext_right Δ))⟩
  filter_upwards [hx.1, hy.1] with i hx hy
  exact fun _ _ _ h => ⟨hx h.1, hy h.2⟩

variable [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
variable {R S T R' S' : Read L A} {d e : Asymptotic u}
variable {x : ∀ i, D i → X i}

variable [∀ i, Finite (Y i)] [∀ i, Nonempty (Y i)]
variable {y : ∀ i, H i → Y i}

namespace Read

abbrev left (B : ∀ i, Env (Y i)) (R : Read L A) : Read L (fun i => (A i).prod (B i)) :=
  R.comap fun _ => Prod.fst

abbrev right (A : ∀ i, Env (X i)) (S : Read L B) : Read L (fun i => (A i).prod (B i)) :=
  S.comap fun _ => Prod.snd

end Read

theorem Ctx.base_prod (L : Series u) (A : ∀ i, Env (X i)) (B : ∀ i, Env (Y i)) :
    base L (fun i => (A i).prod (B i)) = (base L A).prod (base L B) := by
  refine Ctx.ext rfl ?_
  funext i
  simp only [prod_b, base_b, Body.comap_tap, Function.id_comp, ← Body.tap_pair]
  rfl

namespace Ctx
open Read

theorem eval_left (hx : Γ.Assigns A x) (hy : Δ.Assigns B y) (S : Read L A) :
    (Γ.prod Δ).eval (S.left B) (grid x y) = Γ.eval S x := by
  rw [left, eval_comap (hx.prod hy)]
  exact inc_prod_left _ _ _ (fun i z => S.rep.f i (x i z))

/-- Telescope with a reading only on the right: can evaluate it in
isolation on the right, then the main reading on the product context
with this ticket requested on the right. -/
theorem eval_sup_right (hx : Γ.Assigns A x) (hy : Δ.Assigns B y)
    (T : Read L B) (R : Read L (fun i => (A i).prod (B i))) :
    (Γ.prod Δ).eval (T.right A ⊔ R) (grid x y) =
      Δ.eval T y + (Γ.prod (Δ.request T.rep y)).eval R (grid x (fun i z => y i z.1)) := by
  have t : T.right A = Read.mk _ (T.rep.comap (fun _ => Prod.snd)) := by
    rw [← comap_mk (Eventually.of_forall fun _ => Env.local_snd), mk_rep]
  rw [t, eval_mk_sup (hx.prod hy)]
  let r i z := T.rep.f i (y i z)
  exact congrArg₂ _ (inc_prod_right _ _ _ r)
    ((Γ.prod_att_right Δ _ r).eval R (grid x (fun i z => y i z.1)))

end Ctx

namespace Read
open Ctx

theorem cost_on_prod (R : Read L (fun i => (A i).prod (B i))) :
    R.cost = ((base L A).prod (base L B)).eval R (grid (fun _ => id) (fun _ => id)) := by
  rw [cost, base_prod]; rfl

theorem cost_prod (R : Read L A) (S : Read L B) :
    (R.left B ⊔ S.right A).cost = R.cost + S.cost := by
  have hx := assigns_base L A
  have hy := assigns_base L B
  rw [cost_on_prod, sup_comm, eval_sup_right hx hy,
    eval_left hx (hy.ext ((base L B).request_ext S.rep (fun _ => id))), add_comm]
  rfl

theorem cost_left (B : ∀ i, Env (Y i)) (R : Read L A) : (R.left B).cost = R.cost := by
  rw [cost_on_prod, eval_left (assigns_base ..) (assigns_base ..)]; rfl

theorem cost_right (A : ∀ i, Env (X i)) (S : Read L B) : (S.right A).cost = S.cost := by
  have h := cost_prod (⊥ : Read L A) S
  rwa [left, comap_bot (Eventually.of_forall fun _ => Env.local_fst),
    bot_sup_eq, cost_bot, zero_add] at h

end Read

section Pi

variable {κ : Type} [Fintype κ] {X : κ → ι → Type}
variable [∀ j i, Finite (X j i)] [∀ j i, Nonempty (X j i)]
variable {A : ∀ j i, Env (X j i)}

abbrev ProbeRequest.pi (p : ∀ j, ProbeRequest L (X j)) : ProbeRequest L (fun i => ∀ j, X j i) :=
  ⟨_, Raw.pi (fun j => (p j).P), fun i x j => (p j).f i (x j)⟩

theorem Ctx.base_pi (L : Series u) (A : ∀ j i, Env (X j i)) :
    base L (fun i => Env.pi (fun j => A j i)) =
      pi (fun j => base L (A j)) := by
  refine Ctx.ext rfl ?_
  funext i
  simp only [pi_b, base_b, Body.comap_tap, Function.id_comp]
  exact tap_pi ..

open World

theorem Read.sup_pi (R : ∀ j, Read L (A j)) :
    (Finset.univ.sup (fun j => (R j).comap (fun _ x => x j)) :
      Read L (fun i => Env.pi (fun j => A j i))) =
      Read.mk _ (ProbeRequest.pi (fun j => (R j).rep)) := by
  refine ext fun W x hx => ?_
  simp only [sees_finset_sup, Finset.mem_univ, forall_true_left,
    sees_mk, hx, true_and, ProbeRequest.pi, supplies_pi]
  refine forall_congr' fun j => ?_
  rw [sees_comap, and_iff_right hx]
  conv_lhs => rw [← Read.mk_rep (R j)]
  rw [sees_mk, and_iff_right (assigns_pi.mp hx j)]
  exact Eventually.of_forall fun _ _ _ _ h => h j

theorem Read.cost_pi (R : ∀ j, Read L (A j)) :
    (Finset.univ.sup (fun j => (R j).comap (fun _ x => x j)) :
      Read L (fun i => Env.pi (fun j => A j i))).cost =
        ∑ j, (R j).cost := by
  rw [sup_pi, cost, Ctx.eval_mk (Ctx.assigns_base ..), Ctx.base_pi]
  exact Ctx.inc_pi (fun j => Ctx.base L (A j)) (fun j => (R j).rep.P) (fun j => (R j).rep.f)

end Pi

/-! ### Decoupling and fresh variables -/

namespace Ctx

variable {R : Read L (fun i => (A i).prod (B i))} {S : Read L A} {T : Read L B}

theorem eval_unlock (hx : Γ.Assigns A x) (hy : Δ.Assigns B y)
    (U : Read L B) (hs : S.left B ≤ R ⊔ U.right A) : Γ.eval S x ≤ (Γ.prod Δ).eval R (grid x y) := by
  -- Go high enough on the right that the advice is supplied.
  obtain ⟨t,ht,h⟩ := ((eventually_ge_atTop 0).and
    (Δ.supplies_shift_up U.rep.P (fun i z => U.rep.f i (y i z)))).exists
  let Δ' := Δ.shift (fun i => up (t i))
  have hy' : Δ'.Assigns B y :=
    ⟨hy.1, at_shift.mpr (hy.2.cool (Eventually.of_forall fun i _ => by simpa using ht i))⟩
  -- Supplied advice contributes zero, even after requesting R.
  have k := (Γ.prod Δ').request_ext R.rep (grid x y)
  have hh := ((h.ext (Γ.prod_ext_right Δ')).ext k).inc
  rw [← eval_left hx hy' S]
  refine (eval_mono (hx.prod hy') hs).trans ?_
  rw [Read.right, eval_sup (hx.prod hy'), eval_comap ((hx.prod hy').ext k)]
  exact (add_eq_left.mpr hh).trans_le (inc_prod_shift_le _ _ _ _ ht)

theorem eval_decouple (hx : Γ.Assigns A x) (hy : Δ.Assigns B y)
    (ht : T.right A ≤ R) (U : Read L B) (hs : S.left B ≤ R ⊔ U.right A) :
    Γ.eval S x + Δ.eval T y ≤ (Γ.prod Δ).eval R (grid x y) := by
  -- Request T on the right before evaluating R, and unlock.
  rw [← sup_eq_right.mpr ht, eval_sup_right hx hy, add_comm]
  exact add_le_add le_rfl (eval_unlock hx (hy.ext (Δ.request_ext T.rep y)) U hs)

theorem eval_decouple' (hx : Γ.Assigns A x) (hy : Δ.Assigns B y)
    (hs : S.left B ≤ R) (U : Read L A) (ht : T.right A ≤ R ⊔ U.left B) :
    Γ.eval S x + Δ.eval T y ≤ (Γ.prod Δ).eval R (grid x y) := by
  let f i := Prod.swap (α := Y i) (β := X i)
  have hf : ∀ᶠ i in u, ((B i).prod (A i)).Local ((A i).prod (B i)) (f i) :=
    Eventually.of_forall fun _ _ _ _ h => ⟨h.2,h.1⟩
  rw [add_comm]
  have he : (Δ.prod Γ).eval (R.comap f : Read L (fun i => (B i).prod (A i))) (grid y x) =
      (Γ.prod Δ).eval R (grid x y) := by
    rw [eval_comap (hy.prod hx)]
    exact (Γ.iso_swap Δ).eval R (grid x y)
  rw [← he]
  refine eval_decouple hy hx ?_ U ?_
  · have h := Read.comap_mono hf hs
    rw [Read.left, Read.comap_comap (Eventually.of_forall fun _ => Env.local_fst) hf] at h
    exact h
  · have h := Read.comap_mono hf ht
    rw [Read.comap_sup hf, Read.left, Read.right,
      Read.comap_comap (Eventually.of_forall fun _ => Env.local_fst) hf,
      Read.comap_comap (Eventually.of_forall fun _ => Env.local_snd) hf] at h
    exact h

end Ctx

namespace Read
open Ctx

theorem cost_decouple {S : Read L A} {T : Read L B} {R : Read L (fun i => (A i).prod (B i))}
    (ht : T.right A ≤ R) (D : Read L B) (hs : S.left B ≤ R ⊔ D.right A) :
    S.cost + T.cost ≤ R.cost := by
  rw [cost_on_prod R]
  exact eval_decouple (assigns_base ..) (assigns_base ..) ht D hs

theorem cost_decouple' {S : Read L A} {T : Read L B} {R : Read L (fun i => (A i).prod (B i))}
    (hs : S.left B ≤ R) (D : Read L A) (ht : T.right A ≤ R ⊔ D.left B) :
    S.cost + T.cost ≤ R.cost := by
  rw [cost_on_prod R]
  exact eval_decouple' (assigns_base ..) (assigns_base ..) hs D ht

theorem ub_fresh {D : Read L A} {T : Read L B} {E : Read L (fun i => (A i).prod (B i))}
    (he : E.UB ⊥ e) (ht : T.right A ≤ E ⊔ D.left B) (h : (R.left B).UB (S.left B ⊔ E) d) :
    R.UB S (d + (e - T.cost)) := by
  have h' : (R.left B ⊔ E).UB (S.left B) (d+e) := by
    have k := h.sup_right E
    rw [sup_assoc, sup_idem] at k
    simpa only [sup_bot_eq] using k.trans (he.sup_left _)
  intro X _ _ Γ x hx
  rw [← add_sub_assoc, ← add_sub_assoc, le_sub_iff_add_le]
  have hy := assigns_base L B
  have k := h' (hx.prod hy)
  rw [eval_left hx hy] at k
  exact le_trans (eval_decouple' hx hy le_sup_left D (ht.trans (sup_le_sup le_sup_right le_rfl))) k

theorem bound_fresh {D : Read L A} {T : Read L B} {E : Read L (fun i => (A i).prod (B i))}
    (he : E.Bound ⊥ e) (ht : T.right A ≤ E ⊔ D.left B) (h : (R.left B).Bound (S.left B ⊔ E) d) :
    R.Bound S (d + (e - T.cost)) := by
  have h' : (R.left B ⊔ E).Bound (S.left B) (d+e) := by
    have k := h.sup_right E
    rw [sup_assoc, sup_idem] at k
    simpa only [sup_bot_eq] using k.trans (he.sup_left _)
  intro U
  rw [← add_sub_assoc, ← add_sub_assoc, le_sub_iff_add_le]
  have k := h' (U.left B)
  have left_sup (R U : Read L A) : (R ⊔ U).left B = R.left B ⊔ U.left B :=
    comap_sup (Eventually.of_forall fun _ => Env.local_fst) _ _
  rw [sup_right_comm, ← left_sup, ← left_sup, cost_left] at k
  exact le_trans (cost_decouple' le_sup_left D (ht.trans (sup_le_sup le_sup_right le_rfl))) k

end Read

end OAI.NumberTheory.Beal.ProbeCalculus
