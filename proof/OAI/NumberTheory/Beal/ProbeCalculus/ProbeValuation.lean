module -- Revised for ShortFLT9, adapted from OpenAI.

public import OAI.NumberTheory.Beal.ProbeCalculus.ProbeBasic

import OAI.NumberTheory.Beal.ProbeCalculus.SaturationSupplies

@[expose] public noncomputable section
namespace OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Cone Filter
open scoped Classical

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {X Y Z : ι → Type}
variable {C : ι → Type} [∀ i, Finite (C i)] [∀ i, Nonempty (C i)]
variable {I J K : Sector} {a b c : Plane} {s t : ι → Plane}
variable {x x' : W.Val X} {y : W.Val Y} [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]

namespace Raw

/-- The context on a free sector-I port and seed, carrying the probe itself. -/
@[simps]
def port (P : Raw L X) (I : Sector) : Ctx L (fun i => X i × P.Y i) where
  A i := (Env.atom I (X i)).prod (P.B i)
  b := P.b
  sep := P.sep

def len (P : Raw L X) (I : Sector) : Asymptotic u := (P.port I).price - P.seed.price

theorem typed_port (P : Raw L X) (I : Sector) : (P.port I).Typed I (fun _ => Prod.fst) :=
  .of_forall fun _ => Env.local_atom.mp Env.local_fst

theorem supplies_port (P : Raw L X) (I : Sector) : (P.port I).Supplies P (fun _ => Prod.fst) :=
  Ctx.Occurs.supplies ⟨fun _ => Prod.snd, .of_forall fun _ => Env.local_snd,
    Ctx.free_valid P.valid
      (.of_forall fun _ => ⟨0, by rw [zero_add]; exact (Body.comap_id _).symm⟩)⟩

end Raw

namespace Ctx

/-- Exchange seeds and change variable in the port. -/
def portSwap {A G U V : Type} [AddCommGroup G] (x : A → G) :
    (A × (G × V)) × U ≃ (A × (G × U)) × V where
  toFun z := ((z.1.1, x z.1.1 + z.1.2.1, z.2), z.1.2.2)
  invFun z := ((z.1.1, -x z.1.1 + z.1.2.1, z.2), z.1.2.2)
  left_inv _ := by simp
  right_inv _ := by simp

theorem port_swap (P Q : Raw L X) {Γ : Ctx L C} {x : ∀ i, C i → X i} (hx : Γ.Typed I x) :
    ((Γ.prod (P.port I)).att Q (fun i z => -x i z.1 + z.2.1)).Iso
      ((Γ.prod (Q.port I)).att P (fun i z => x i z.1 + z.2.1))
      (fun i => portSwap (x i)) where
  env := by
    -- Keep the context and exchange the seeds. Translate the port by x to go forward
    -- and by −x to go back.
    refine hx.mono fun i hi => Env.isIso_iff.mpr ⟨?_,?_⟩
    · intro J _ _ h
      have hx' := Env.local_atom.mpr hi h.1.1
      exact ⟨⟨h.1.1, (additiveEnv_atom I).add hx' h.1.2.1, h.2⟩, h.1.2.2⟩
    · intro J _ _ h
      have hx' := Env.local_atom.mpr hi h.1.1
      have ha := additiveEnv_atom (X := X i) I
      exact ⟨⟨h.1.1, ha.add (ha.neg hx') h.1.2.1, h.2⟩, h.1.2.2⟩
  body := .of_forall fun i => by
    simp only [prod_b, att_b, Raw.port_b, Body.comap_add, Body.comap_comap,
      Function.comp_def, portSwap, Equiv.coe_fn_mk, neg_add_cancel_left]
    exact add_right_comm ..

variable {Γ : Ctx L C} {x : ∀ i, C i → X i}

theorem port_mixed (P : Raw L X) {Q : Raw L X} (hx : Γ.Typed I x) (hq : Γ.Supplies Q x) :
    (Γ.prod (Q.port I)).inc P (fun i z => x i z.1 + z.2.1) + Q.len I =
      (P.port I).inc Q (fun _ => Prod.fst) + P.len I := by
  have h : (Γ.prod (P.port I)).inc Q (fun i z => -x i z.1 + z.2.1) =
      (P.port I).inc Q (fun _ => Prod.fst) :=
    ((hq.neg.ext (Γ.prod_ext_left (P.port I))).inc_add (fun _ z => z.2.1)).trans
      (inc_prod_right Γ (P.port I) Q (fun _ => Prod.fst))
  rw [← h, inc, inc, (port_swap P Q hx).price, price_prod, price_prod]
  -- Each port price cancels with the same term in its length.
  have cancel (a b c d e : Asymptotic u) :
      a - (b+c) - d + (c-e) = a - b - (d+e) := by
    rw [sub_add_sub_comm, sub_add_eq_sub_sub a b c, sub_add_cancel]
  rw [Raw.len, Raw.len, cancel, cancel, add_comm P.seed.price]

theorem port_reciprocity (P Q : Raw L X) (I : Sector) :
    (Q.port I).inc P (fun _ => Prod.fst) + Q.len I =
      (P.port I).inc Q (fun _ => Prod.fst) + P.len I := by
  have hx : P.seed.Typed I (fun i _ => (0 : X i)) := .of_forall fun _ _ _ _ => rfl
  rw [← port_mixed P hx (supplies_const ..)]
  simp only [zero_add]
  rw [← inc_prod_right P.seed (Q.port I) P (fun _ => Prod.fst)]

/-- The universal increment bound. -/
theorem inc_le_port (P : Raw L X) {Q : Raw L X} (hx : Γ.Typed I x) (hq : Γ.Supplies Q x) :
    Γ.inc P x ≤ (Q.port I).inc P (fun _ => Prod.fst) :=
  (Γ.inc_le_inc_add (Q.port I) P x (fun _ => Prod.fst)).trans
    (le_of_eq (add_right_cancel
      ((port_mixed P hx hq).trans (port_reciprocity P Q I).symm)))

end Ctx

namespace Probe

/-- Length, the port cost above seed cost. -/
@[no_expose] def len (P : Probe L I X) : Asymptotic u := P.rep.len I

theorem len_def (P : Probe L I X) : P.len = P.rep.len I := by unfold len; rfl

theorem port_inc_eq_zero {P Q : Raw L X} :
    (Q.port I).inc P (fun _ => Prod.fst) = 0 ↔ mk I P ≤ mk I Q := by
  rw [mk_le_mk]
  constructor
  · intro h _ _ _ Γ x hx hq _ _ _ Δ f he
    exact le_antisymm ((Ctx.inc_le_port P (hx.ext he) (hq.ext he)).trans h.le) (Δ.inc_nonneg ..)
  · exact fun h => (h _ _ _ (Q.typed_port I) (Q.supplies_port I)).inc

theorem len_mk (I : Sector) (P : Raw L X) : (mk I P).len = P.len I := by
  have h := Ctx.port_reciprocity P (mk I P).rep I
  rwa [port_inc_eq_zero.mpr (mk_rep _).ge, port_inc_eq_zero.mpr (mk_rep _).le,
    zero_add, zero_add, ← len_def] at h

variable {P Q : Probe L I X}

theorem len_strictMono : StrictMono (len : Probe L I X → Asymptotic u) := by
  intro P Q h
  obtain ⟨P,rfl⟩ := mk_surjective P
  obtain ⟨Q,rfl⟩ := mk_surjective Q
  have e := Ctx.port_reciprocity Q P I
  rw [port_inc_eq_zero.mpr h.le, zero_add] at e
  have hpos : 0 < (P.port I).inc Q (fun _ => Prod.fst) :=
    lt_of_le_of_ne ((P.port I).inc_nonneg ..) (Ne.symm (mt port_inc_eq_zero.mp h.not_ge))
  rw [len_mk, len_mk, ← e]
  exact lt_add_of_pos_left _ hpos

theorem len_mono : Monotone (len : Probe L I X → Asymptotic u) := len_strictMono.monotone

theorem eq_of_len (h : P ≤ Q) (hl : P.len = Q.len) : P = Q :=
  h.eq_or_lt.resolve_right (fun k => (len_strictMono k).ne hl)

theorem eq_of_len_le (h : P ≤ Q) (hl : Q.len ≤ P.len) : P = Q :=
  eq_of_len h (le_antisymm (len_mono h) hl)

end Probe

/-! ### The modular valuation -/

namespace Raw

variable (P : Raw L X) (Q : Raw L Y) (f : ∀ i, X i →+ Y i)

theorem seed_ask : (P.ask Q f).seed = (P.prod Q).seed := by
  refine Ctx.ext rfl (funext fun i => ?_)
  simp only [seed_b, ask, Body.comap_comap, Function.comp_def, map_zero]
  rfl

theorem seed_tr (I : Sector) : (P.tr I Q f).seed = (P.ask Q f).port I := by
  refine Ctx.ext rfl (funext fun i => ?_)
  simp only [seed_b, port_b, tr, ask, Body.comap_comap, Function.comp_def, zero_add]

theorem port_ask (I : Sector) :
    ((P.ask Q f).port I).Iso ((P.port I).att Q (fun i z => f i z.1))
      (fun _ => Equiv.prodAssoc ..) where
  env := .of_forall fun _ _ _ _ => and_assoc
  body := .of_forall fun i => by
    simp only [Ctx.att_b, port_b, ask, prod, Body.comap_add, Body.comap_comap]
    rfl

def trEquiv (i : ι) : Y i × X i × (P.Y i × Q.Y i) ≃ (X i × P.Y i) × (Y i × Q.Y i) where
  toFun z := ((z.2.1,z.2.2.1),(z.1 + f i z.2.1,z.2.2.2))
  invFun z := (z.2.1 - f i z.1.1,z.1.1,z.1.2,z.2.2)
  left_inv _ := by simp
  right_inv _ := by simp

/-- Reorder (y, x, p, q) as ((x, p), (y + f x, q)). The inverse subtracts f x. -/
theorem port_tr (h : I ≤ J) :
    ((P.port I).prod (Q.port J)).Iso ((P.tr I Q f).port J) (trEquiv P Q f) where
  env := .of_forall fun i => Env.isIso_iff.mpr ⟨by
    intro _ _ _ hz
    have he k := congrArg (f i) (hz.2.1 (h.trans k))
    exact ⟨⟨hz.2.1, hz.2.2.1⟩, fun k => congrArg₂ (·+·) (hz.1 k) (he k), hz.2.2.2⟩, by
    intro _ _ _ hz
    have he k := congrArg (f i) (hz.1.1 (h.trans k))
    exact ⟨fun k => congrArg₂ (·-·) (hz.2.1 k) (he k), hz.1.1, hz.1.2, hz.2.2⟩⟩
  body := .of_forall fun i => by
    simp only [Ctx.prod_b, port_b, tr, prod, Body.comap_add, Body.comap_comap]
    rfl

theorem len_ask (I : Sector) :
    (P.ask Q f).len I = P.len I + (P.port I).inc Q (fun i z => f i z.1) := by
  rw [len, len, Ctx.inc, ← (port_ask P Q f I).price, seed_ask, seed_price_prod,
    sub_add_sub_comm, add_sub_cancel]

theorem len_ask_add_tr (h : I ≤ J) :
    (P.ask Q f).len I + (P.tr I Q f).len J = P.len I + Q.len J := by
  unfold len
  rw [seed_tr, (port_tr P Q f h).price, Ctx.price_prod, seed_ask, seed_price_prod,
    sub_add_sub_cancel', sub_add_sub_comm]

end Raw

def Probe.cap (P : Probe L I X) (a : Plane) : Asymptotic u :=
  P.len - (Probe.tap a : Probe L I X).len

namespace Probe

def defect (P Q : Probe L I X) : Asymptotic u := (P ⊔ Q).len - Q.len

def Close (P Q : Probe L I X) (d : Asymptotic u) : Prop := P.defect Q ≤ d ∧ Q.defect P ≤ d

theorem len_ask_add_tr (P : Probe L I X) (Q : Probe L J Y) (f : ∀ i, X i →+ Y i) (h : I ≤ J) :
    (P.ask Q f).len + (P.tr Q f).len = P.len + Q.len := by
  simpa [ask, tr, len_mk, len_mk, len_def P, len_def Q] using P.rep.len_ask_add_tr Q.rep f h

theorem len_sup_add_len_inf (P Q : Probe L I X) : (P ⊔ Q).len + (P ⊓ Q).len = P.len + Q.len :=
  len_ask_add_tr P Q (fun _ => .id _) le_rfl

theorem defect_mk (I : Sector) (P Q : Raw L X) :
    (mk I P).defect (mk I Q) = (Q.port I).inc P (fun _ => Prod.fst) := by
  rw [defect, sup_comm, ← ask_id, ← mk_ask _ _ _ le_rfl, len_mk, len_mk,
    Raw.len_ask, add_sub_cancel_left]
  rfl

end Probe

theorem Ctx.inc_le_defect {P Q : Raw L X} {Γ : Ctx L C} {x : ∀ i, C i → X i}
    (hx : Γ.Typed I x) (hq : Γ.Supplies Q x) :
    Γ.inc P x ≤ (Probe.mk I P).defect (Probe.mk I Q) := by simp_all [Probe.defect_mk, inc_le_port]

/-! ### Defect and approximation -/

variable {P Q R : Probe L I X}
namespace Probe

theorem defect_nonneg (P Q : Probe L I X) : 0 ≤ P.defect Q := sub_nonneg.mpr (len_mono le_sup_right)

@[simp] theorem defect_eq_zero : P.defect Q = 0 ↔ P ≤ Q := by
  rw [defect, sub_eq_zero, ← sup_eq_right]
  exact ⟨fun h => (eq_of_len le_sup_right h.symm).symm, congrArg len⟩

@[simp] theorem defect_le_zero : P.defect Q ≤ 0 ↔ P ≤ Q := by
  rw [← defect_eq_zero]
  exact ⟨fun h => le_antisymm h (defect_nonneg ..), Eq.le⟩

@[simp] theorem defect_self (P : Probe L I X) : P.defect P = 0 := by simp

theorem defect_of_ge (h : Q ≤ P) : P.defect Q = P.len - Q.len := by rw [defect, sup_eq_left.mpr h]

theorem defect_eq_sub_inf (P Q : Probe L I X) : P.defect Q = P.len - (P ⊓ Q).len := by
  rw [defect, sub_eq_sub_iff_add_eq_add, len_sup_add_len_inf]

theorem len_sub_le_defect (P Q : Probe L I X) : P.len - Q.len ≤ P.defect Q :=
  sub_le_sub_right (len_mono le_sup_left) _

theorem defect_mono {P' Q' : Probe L I X} (hp : P ≤ P') (hq : Q' ≤ Q) :
    P.defect Q ≤ P'.defect Q' := by
  calc
    _ ≤ P'.defect Q := sub_le_sub_right (len_mono (sup_le_sup_right hp _)) _
    _ ≤ P'.defect Q' := by
      rw [defect_eq_sub_inf, defect_eq_sub_inf]
      exact sub_le_sub_left (len_mono (inf_le_inf_left _ hq)) _

theorem defect_sup_right (P Q R : Probe L I X) : (P ⊔ R).defect (Q ⊔ R) ≤ P.defect Q := by
  convert defect_mono (P := P) le_rfl (show Q ≤ Q ⊔ R from le_sup_left) using 1
  rw [defect, defect, sup_assoc, sup_eq_right.mpr le_sup_right]

theorem cap_nonneg (h : tap a ≤ P) : 0 ≤ P.cap a := sub_nonneg.mpr (len_mono h)

theorem defect_tap_right (h : tap a ≤ P) : P.defect (tap a) = P.cap a := defect_of_ge h

theorem defect_triangle (P Q R : Probe L I X) : P.defect R ≤ P.defect Q + Q.defect R := by
  apply le_of_sub_nonpos
  rw [sub_add_eq_sub_sub_swap, sub_nonpos, defect, defect, sub_sub_sub_cancel_right]
  exact (len_sub_le_defect ..).trans (defect_sup_right ..)

end Probe

namespace World

/-- Supply of probes is closed under approximation in defect. -/
theorem has_of_approx (hx : W.Typed I x)
    (h : ∀ ε : ℝ, 0 < ε → ∃ Q : Probe L I X, W.Has Q x ∧ P.defect Q ≤ Asymptotic.const u ε) :
    W.Has P x := by
  rw [has_iff]
  refine ⟨hx, hx.1, ?_⟩
  filter_upwards [W.eventually_root_le, hx.1, hx.2] with c hc r ht
  intro D _ _ Δ f he
  refine le_antisymm (Asymptotic.le_of_forall_le_add_const fun ε hε => ?_) (Δ.inc_nonneg ..)
  obtain ⟨Q,hq,hd⟩ := h ε hε
  refine (Ctx.inc_le_defect (ht.ext he) (((has_iff.mp hq).2.eval hc r).ext he)).trans ?_
  rwa [Probe.mk_rep, Probe.mk_rep, zero_add]

end World

/-! ### Lengths of products -/

namespace Raw

theorem port_pi {κ : Type} [Fintype κ] {X : κ → ι → Type}
    [∀ j i, Finite (X j i)] [∀ j i, AddCommGroup (X j i)] (I : Sector) (P : ∀ j, Raw L (X j)) :
    (Ctx.pi (fun j => (P j).port I)).Iso ((pi P).port I)
      (fun _ => (Equiv.arrowProdEquivProdArrow ..).symm) where
  env := .of_forall fun i _ _ _ =>
    ⟨fun h j => ⟨fun k => congrFun (h.1 k) j, h.2 j⟩,
      fun h => ⟨fun k => funext fun j => (h j).1 k, fun j => (h j).2⟩⟩
  body := .of_forall fun i => by
    rw [port_b, Ctx.pi_b, Body.comap_sum]
    simp only [port_b, Body.comap_comap]
    rfl

end Raw

variable {P Q R : Probe L I X}
namespace Probe

theorem len_pi {κ : Type} [Fintype κ] {X : κ → ι → Type}
    [∀ j i, Finite (X j i)] [∀ j i, AddCommGroup (X j i)] (P : ∀ j, Probe L I (X j)) :
    (pi P).len = ∑ j, (P j).len := by
  have he := mk_pi (I := I) (fun j => (P j).rep)
  simp only [mk_rep] at he
  rw [← he, len_mk]
  simp_rw [len_def]
  unfold Raw.len
  rw [(Raw.port_pi ..).price, Ctx.price_pi, Raw.seed_price_pi, Finset.sum_sub_distrib]

end Probe

end OAI.NumberTheory.Beal.ProbeCalculus
