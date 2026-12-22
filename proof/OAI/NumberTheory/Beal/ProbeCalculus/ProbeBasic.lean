module -- Revised for ShortFLT9, adapted from OpenAI.

public import OAI.NumberTheory.Beal.ProbeCalculus.SaturationWorld

import OAI.NumberTheory.Beal.ProbeCalculus.SaturationSupplies

@[expose] public noncomputable section
namespace OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Cone Filter
open scoped Classical

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {X Y Z : ι → Type}
variable {I J K : Sector} {a b c : Plane} {s t : ι → Plane}
variable {x x' : W.Val X} {y : W.Val Y} [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]

structure Probe (L : Series u) (I : Sector) (X : ι → Type)
    [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)] where
  ofPred ::
  pred : ∀ W : World L, W.Val X → Prop
  repr : ∃ p : Raw L X, pred = fun W x => W.Typed I x ∧ W.Supplies p x

def World.Has (W : World L) (P : Probe L I X) (x : W.Val X) : Prop := P.pred W x

variable {P Q : Probe L I X}

namespace Probe

/-- Project raw probe to probe on sector I. -/
def mk (I : Sector) (P : Raw L X) : Probe L I X := ⟨_,P,rfl⟩

theorem ext (h : ∀ (W : World L) (x : W.Val X), W.Has P x ↔ W.Has Q x) : P = Q := by
  have he : P.pred = Q.pred := by funext W x; exact propext (h W x)
  cases P; cases Q; cases he; rfl

instance : PartialOrder (Probe L I X) where
  le P Q := ∀ (W : World L) (x : W.Val X), W.Has Q x → W.Has P x
  le_refl _ _ _ h := h
  le_trans _ _ _ h k W x := (h W x) ∘ (k W x)
  le_antisymm _ _ h k := ext fun W x => ⟨k W x, h W x⟩

def rep (P : Probe L I X) : Raw L X := P.repr.choose

@[simp] theorem mk_rep (P : Probe L I X) : mk I P.rep = P := by
  exact ext fun W x => (iff_of_eq (congrFun (congrFun P.repr.choose_spec W) x).symm)

theorem mk_surjective : Function.Surjective (mk I : Raw L X → _) := fun P => ⟨_,mk_rep P⟩

end Probe

theorem Probe.le_iff : P ≤ Q ↔ ∀ (W : World L) (x : W.Val X), W.Has Q x → W.Has P x := Iff.rfl

namespace World

theorem Has.mono (hx : W.Has Q x) (h : P ≤ Q) : W.Has P x := Probe.le_iff.mp h W x hx

theorem has_mk {P : Raw L X} : W.Has (Probe.mk I P) x ↔ W.Typed I x ∧ W.Supplies P x := Iff.rfl

theorem has_iff : W.Has P x ↔ W.Typed I x ∧ W.Supplies P.rep x := by rw [← has_mk, Probe.mk_rep]

theorem Has.typed (hx : W.Has P x) : W.Typed I x := (has_iff.mp hx).1

theorem Has.congr (hx : W.Has P x) (h : ∀ᶠ i in u, x i = x' i) : W.Has P x' := by
  rw [has_iff] at hx ⊢
  exact ⟨hx.1.congr h, hx.2.congr h⟩

theorem has_const (W : World L) (P : Probe L I X) (f : ∀ i, X i) : W.Has P (fun i _ => f i) :=
  has_iff.mpr ⟨typed_const .., supplies_const ..⟩

@[simp] theorem has_zero : W.Has P 0 := W.has_const _ (fun _ => 0)

theorem Has.add (hx : W.Has P x) (hx' : W.Has P x') : W.Has P (x + x') := by
  rw [has_iff] at hx hx' ⊢
  exact ⟨hx.1.add hx'.1, hx.2.add hx'.2⟩

theorem Has.neg (hx : W.Has P x) : W.Has P (-x) := by
  rw [has_iff] at hx ⊢
  exact ⟨hx.1.neg, hx.2.neg⟩

theorem Has.sub (hx : W.Has P x) (hx' : W.Has P x') :
    W.Has P (x - x') := by rw [sub_eq_add_neg]; exact hx.add hx'.neg

theorem has_sum {κ : Type*} {x : κ → W.Val X} {d : Finset κ} (h : ∀ j ∈ d, W.Has P (x j)) :
    W.Has P (∑ j ∈ d, x j) := Finset.sum_induction x (W.Has P) (fun _ _ => Has.add) has_zero h

end World

theorem Probe.mk_le_mk {P Q : Raw L X} :
    Probe.mk I P ≤ Probe.mk I Q ↔
      ∀ (C : ι → Type) [∀ i, Finite (C i)] [∀ i, Nonempty (C i)]
        (Γ : Ctx L C) (x : ∀ i, C i → X i),
        Γ.Typed I x → Γ.Supplies Q x → Γ.Supplies P x := by
  simp only [Probe.le_iff, World.has_mk]
  constructor
  · intro h C _ _ Γ x hx hq
    exact World.generic_supplies.mp
      (h _ _ ⟨World.generic_typed hx, World.generic_supplies.mpr hq⟩).2
  · exact fun h W x ⟨hx,hq⟩ => ⟨hx,hx.1,(hx.2.and hq.2).mono fun _ hc => h _ _ _ hc.1 hc.2⟩

/-! ### Taps, restrictions, products and shifts -/

namespace Probe

def tapSeq (s : ι → Plane) : Probe L I X := mk I (Raw.tap s)

def tap (a : Plane) : Probe L I X := tapSeq (fun _ => a)

def res (P : Probe L I X) (J : Sector) : Probe L J X := mk J P.rep

def pi {κ : Type} [Finite κ] {Y : κ → ι → Type}
    [∀ j i, Finite (Y j i)] [∀ j i, AddCommGroup (Y j i)]
    (Q : ∀ j, Probe L I (Y j)) : Probe L I (fun i => ∀ j, Y j i) :=
  letI := Fintype.ofFinite κ
  mk I (Raw.pi (fun j => (Q j).rep))

def ofBody (L : Series u) (I : Sector) {X : ι → Type} [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
    (b : ∀ i, Body (L.lab i) (X i)) : Probe L I X :=
  if h : Valid L b then mk I (Raw.ofBody h) else tap 0

def shiftSeq (P : Probe L I X) (s : ι → Plane) : Probe L I X := mk I (P.rep.shift s)

def shift (P : Probe L I X) (a : Plane) : Probe L I X := P.shiftSeq (fun _ => a)

theorem mk_tap (s : ι → Plane) : mk I (Raw.tap s) = (tapSeq s : Probe L I X) := rfl

theorem mk_ofBody {b : ∀ i, Body (L.lab i) (X i)} (h : Valid L b) :
    mk I (Raw.ofBody h) = ofBody L I b := by rw [ofBody, dite_eq_left h]

end Probe

namespace World

theorem has_res (h : J ≤ I) : W.Has (P.res J) x ↔ W.Typed J x ∧ W.Has P x := by
  rw [Probe.res, has_mk, has_iff (P := P)]
  exact ⟨fun hx => ⟨hx.1,hx.1.mono h,hx.2⟩, fun hx => ⟨hx.1,hx.2.2⟩⟩

end World

theorem Probe.mk_res (P : Raw L X) (h : J ≤ I) : mk J P = (mk I P).res J := by
  refine ext fun W x => ?_
  rw [World.has_res h, World.has_mk, World.has_mk]
  exact ⟨fun hx => ⟨hx.1,hx.1.mono h,hx.2⟩, fun hx => ⟨hx.1,hx.2.2⟩⟩

theorem World.shiftSeq_surjective (s : ι → Plane) :
    Function.Surjective (fun W : World L => W.shiftSeq s) :=
  fun W => ⟨W.shiftSeq (-s), by simp [shiftSeq_shiftSeq]⟩

namespace World

theorem has_tapSeq : W.Has (Probe.tapSeq s : Probe L I X) x ↔ W.Typed I x ∧ W.AtSeq s x := by
  rw [Probe.tapSeq, has_mk, supplies_tap]

theorem has_tap : W.Has (Probe.tap a : Probe L I X) x ↔ W.Typed I x ∧ W.At a x := has_tapSeq

theorem has_shiftSeq : (W.shiftSeq s).Has (P.shiftSeq s) x ↔ W.Has P x := by
  rw [Probe.shiftSeq, has_mk, shiftSeq_typed, supplies_shift]
  exact has_iff.symm

theorem has_shift : (W.shift a).Has (P.shift a) x ↔ W.Has P x := has_shiftSeq

theorem has_mk_pi {κ : Type} [Fintype κ] {X : κ → ι → Type}
    [∀ j i, Finite (X j i)] [∀ j i, AddCommGroup (X j i)]
    {P : ∀ j, Raw L (X j)} {x : W.Val (fun i => ∀ j, X j i)} :
    W.Has (Probe.mk I (Raw.pi P)) x ↔
      ∀ j, W.Has (Probe.mk I (P j)) (fun i w => x i w j) := by
  simp_all [has_mk, typed_pi, supplies_pi, forall_and]

theorem has_pi {κ : Type} [Finite κ] {X : κ → ι → Type}
    [∀ j i, Finite (X j i)] [∀ j i, AddCommGroup (X j i)]
    {P : ∀ j, Probe L I (X j)} {x : W.Val (fun i => ∀ j, X j i)} :
    W.Has (Probe.pi P) x ↔ ∀ j, W.Has (P j) (fun i w => x i w j) := by
  simp only [Probe.pi, has_mk_pi, Probe.mk_rep]

end World

namespace Probe

open World

theorem mk_shift (P : Raw L X) (s : ι → Plane) : mk I (P.shift s) = (mk I P).shiftSeq s := by
  refine ext fun W x => ?_
  obtain ⟨W,rfl⟩ := shiftSeq_surjective s W
  rw [has_shiftSeq, has_mk, has_mk, shiftSeq_typed, supplies_shift]

theorem mk_pi {κ : Type} [Fintype κ] {X : κ → ι → Type}
    [∀ j i, Finite (X j i)] [∀ j i, AddCommGroup (X j i)] (P : ∀ j, Raw L (X j)) :
    mk I (Raw.pi P) = pi (fun j => mk I (P j)) := ext fun _ _ => has_mk_pi.trans has_pi.symm

end Probe

/-! ### Linear maps -/

namespace Raw

/-- Ask for P on x and Q on fx. -/
abbrev ask (P : Raw L X) (Q : Raw L Y) (f : ∀ i, X i →+ Y i) : Raw L X :=
  { P.prod Q with
    b := fun i => ((P.prod Q).b i).comap fun a => ((a.1,f i a.1),a.2)
    valid := valid_comap (P.prod Q).valid
      (fun i _ _ => Prod.ext (Prod.ext rfl (map_add (f i) _ _)) rfl)
      (fun _ _ _ e => Prod.ext (congrArg (fun a => a.1.1) e) (Prod.mk.inj e).2) }

/-- On y, ask that for some I-typed x, there is supply of P on x and Q on y+fx.
After negating the witness, the last test becomes y-fx instead. -/
abbrev tr (P : Raw L X) (I : Sector) (Q : Raw L Y) (f : ∀ i, X i →+ Y i) : Raw L Y where
  Y i := X i × (P.prod Q).Y i
  B i := (Env.atom I (X i)).prod ((P.prod Q).B i)
  addB i := (additiveEnv_atom I).prod ((P.prod Q).addB i)
  b i := ((P.prod Q).b i).comap fun a => ((a.2.1,a.1 + f i a.2.1),a.2.2)
  valid := by
    apply valid_comap (P.prod Q).valid
    · intro i a b
      refine Prod.ext (Prod.ext rfl ?_) rfl
      simp_all [Prod.fst_add, Prod.snd_add, map_add, add_add_add_comm]
    · intro i a b e
      have hx := congrArg (fun p => p.1.1) e
      have hy := congrArg (fun p => p.1.2) e
      have hz := congrArg Prod.snd e
      change a.2.1 = b.2.1 at hx
      change a.1 + f i a.2.1 = b.1 + f i b.2.1 at hy
      rw [hx] at hy
      exact Prod.ext (add_right_cancel hy) (Prod.ext hx hz)

end Raw

namespace Probe

def ask (P : Probe L I X) (Q : Probe L J Y) (f : ∀ i, X i →+ Y i) : Probe L I X :=
  mk I (P.rep.ask Q.rep f)

def tr (P : Probe L I X) (Q : Probe L J Y) (f : ∀ i, X i →+ Y i) : Probe L J Y :=
  mk J (P.rep.tr I Q.rep f)

def pull (P : Probe L I Y) (a : Plane) (f : ∀ i, X i →+ Y i) : Probe L I X := (tap a).ask P f

def transfer (Q : Probe L I Y) (f : ∀ i, X i →+ Y i) (P : Probe L I X) : Probe L I Y := P.tr Q f

end Probe

def World.send (W : World L) (f : ∀ i, X i →+ Y i) : W.Val X →+ W.Val Y where
  toFun x i w := f i (x i w)
  map_zero' := funext fun i => funext fun _ => map_zero (f i)
  map_add' _ _ := funext fun i => funext fun _ => map_add (f i) _ _

omit [∀ i, Finite (X i)] [∀ i, Finite (Y i)] in
theorem World.Typed.send (hx : W.Typed I x) (f : ∀ i, X i →+ Y i) : W.Typed I (W.send f x) :=
  hx.map _

namespace World

section
variable {P : Raw L X} {Q : Raw L Y} {f : ∀ i, X i →+ Y i}

theorem has_mk_ask (h : I ≤ J) :
    W.Has (Probe.mk I (P.ask Q f)) x ↔
      W.Has (Probe.mk I P) x ∧ W.Has (Probe.mk J Q) (W.send f x) := by
  simp only [has_mk]
  constructor
  · intro hx
    obtain ⟨z,hz,hf⟩ := supplies_iff.mp hx.2
    have both := supplies_prod.mp (supplies_iff.mpr ⟨z,hz,(free_comap.mp hf).2⟩)
    exact ⟨⟨hx.1,both.1⟩,(hx.1.mono h).send f,both.2⟩
  · intro both
    obtain ⟨z,hz,hf⟩ := supplies_iff.mp (supplies_prod.mpr ⟨both.1.2,both.2.2⟩)
    exact ⟨both.1.1,supplies_iff.mpr ⟨z,hz,free_comap.mpr ⟨both.1.1.1.pair hz.1, hf⟩⟩⟩

theorem has_mk_tr (h : I ≤ J) :
    W.Has (Probe.mk J (P.tr I Q f)) y ↔
      ∃ x, W.Has (Probe.mk I P) x ∧ W.Has (Probe.mk J Q) (y + W.send f x) := by
  simp only [has_mk]
  constructor
  · intro hy
    -- The first component of the seed supplies the existential witness x.
    obtain ⟨xz,hxz,hf⟩ := supplies_iff.mp hy.2
    have ht := local_atom.mp (local_prod.mp hxz).1
    have hz := (local_prod.mp hxz).2
    have both := supplies_prod.mp (supplies_iff.mpr ⟨_,hz,(free_comap.mp hf).2⟩)
    exact ⟨_, ⟨ht,both.1⟩, hy.1.add ((ht.mono h).send _), both.2⟩
  · rintro ⟨x,hx,hy⟩
    have ht := hy.1.sub ((hx.1.mono h).send f)
    rw [add_sub_cancel_right] at ht
    obtain ⟨z,hz,hf⟩ := supplies_iff.mp (supplies_prod.mpr ⟨hx.2,hy.2⟩)
    exact ⟨ht,supplies_iff.mpr ⟨_, local_prod.mpr ⟨local_atom.mpr hx.1,hz⟩,
      free_comap.mpr ⟨ht.1.pair (hx.1.1.pair hz.1),hf⟩⟩⟩

end

variable {P : Probe L I X} {Q : Probe L J Y}

theorem has_ask {f : ∀ i, X i →+ Y i} (h : I ≤ J) :
    W.Has (P.ask Q f) x ↔ W.Has P x ∧ W.Has Q (W.send f x) := by
  rw [Probe.ask, has_mk_ask h, Probe.mk_rep, Probe.mk_rep]

theorem has_tr {f : ∀ i, X i →+ Y i} (h : I ≤ J) :
    W.Has (P.tr Q f) y ↔ ∃ x, W.Has P x ∧ W.Has Q (y - W.send f x) := by
  rw [Probe.tr, has_mk_tr h, Probe.mk_rep, Probe.mk_rep]
  refine (Equiv.neg (W.Val X)).exists_congr fun x => ?_
  rw [Equiv.neg_apply, map_neg, sub_neg_eq_add]
  exact and_congr_left' ⟨Has.neg, fun h => by simpa using h.neg⟩

theorem has_pull {P : Probe L I Y} {f : ∀ i, X i →+ Y i} :
    W.Has (P.pull a f) x ↔ W.Has (Probe.tap a : Probe L I X) x ∧
      W.Has P (fun i w => f i (x i w)) := has_ask le_rfl

theorem has_transfer {Q : Probe L I Y} {f : ∀ i, X i →+ Y i} :
    W.Has (Q.transfer f P) y ↔
      ∃ x : W.Val X, W.Has P x ∧ W.Has Q (fun i w => y i w - f i (x i w)) := has_tr le_rfl

end World

namespace Probe

open World

theorem mk_ask (P : Raw L X) (Q : Raw L Y) (f : ∀ i, X i →+ Y i) (h : I ≤ J) :
    mk I (P.ask Q f) = (mk I P).ask (mk J Q) f :=
  ext fun _ _ => (has_mk_ask h).trans (has_ask h).symm

end Probe

/-! ### Lattice operations -/

def Probe.patch (P : Probe L I X) (Q : Probe L J X) : Probe L J X := P.tr Q (fun _ => .id _)

namespace World

theorem has_ask_id {Q : Probe L J X} (h : I ≤ J) :
    W.Has (P.ask Q (fun _ => .id _)) x ↔ W.Has P x ∧ W.Has Q x := has_ask h

theorem has_patch {Q : Probe L J X} (h : I ≤ J) :
    W.Has (P.patch Q) x ↔ ∃ y, W.Has P y ∧ W.Has Q (x-y) := has_tr h

end World

namespace Probe
open World

instance : Lattice (Probe L I X) where
  sup P Q := P.ask Q (fun _ => .id _)
  inf P Q := P.patch Q
  le_sup_left _ _ _ _ h := ((has_ask_id le_rfl).mp h).1
  le_sup_right _ _ _ _ h := ((has_ask_id le_rfl).mp h).2
  sup_le _ _ _ h k _ _ hx := (has_ask_id le_rfl).mpr ⟨hx.mono h,hx.mono k⟩
  inf_le_left _ _ _ x h := (has_patch le_rfl).mpr ⟨x,h,by simp⟩
  inf_le_right _ _ _ _ h := (has_patch le_rfl).mpr ⟨0,has_zero,by simpa using h⟩
  le_inf _ _ _ h k _ _ hx := by
    obtain ⟨y,hy,hz⟩ := (has_patch le_rfl).mp hx
    simpa using (hz.mono k).add (hy.mono h)

end Probe

namespace World

@[simp] theorem has_sup : W.Has (P ⊔ Q) x ↔ W.Has P x ∧ W.Has Q x := has_ask_id le_rfl

theorem has_inf : W.Has (P ⊓ Q) x ↔ ∃ y, W.Has P y ∧ W.Has Q (x-y) := has_patch le_rfl

theorem has_sup' {κ : Type*} {d : Finset κ} {hd : d.Nonempty} {P : κ → Probe L I X} :
    W.Has (d.sup' hd P) x ↔ ∀ j ∈ d, W.Has (P j) x := by
  induction hd using Finset.Nonempty.cons_induction with
  | singleton => simp
  | cons j d hj hd ih => rw [Finset.sup'_cons hd, has_sup, ih]; simp

end World

namespace Probe

open World

variable {R : Probe L I X}

theorem modular (Q : Probe L I X) (h : P ≤ R) : P ⊔ (Q ⊓ R) = (P ⊔ Q) ⊓ R := by
  refine le_antisymm (le_inf (sup_le_sup_left inf_le_left _) (sup_le h inf_le_right)) ?_
  intro W x hx
  obtain ⟨hp,y,hy,hz⟩ := (has_sup.trans (and_congr_right' has_inf)).mp hx
  exact has_inf.mpr ⟨y, has_sup.mpr ⟨by simpa using hp.sub (hz.mono h), hy⟩, hz⟩

theorem ask_id (P Q : Probe L I X) : P.ask Q (fun _ => .id _) = P ⊔ Q := rfl

end Probe

end OAI.NumberTheory.Beal.ProbeCalculus
