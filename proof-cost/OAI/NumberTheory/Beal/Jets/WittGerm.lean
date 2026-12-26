module -- Revised for ShortFLT9, adapted from OpenAI.

public import OAI.NumberTheory.Beal.Jets.LateGhost
public import Mathlib.Order.Filter.Finite

/-!
# Witt vectors of germs to germs of truncated Witt vectors

Simple infrastructure for local jet coefficient maps. We use dependent
ring families (the stage ring varies).
-/

public noncomputable section
namespace OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.ABC.Witt Filter

variable {ι : Type}
variable (u : Filter ι) (X : ι → Type) [∀ i, CommRing (X i)]

private def germIdeal : Ideal (∀ i, X i) where
  carrier := {x | ∀ᶠ i in u, x i = 0}
  zero_mem' := Eventually.of_forall fun _ => rfl
  add_mem' := by
    intro x y hx hy
    exact (hx.and hy).mono fun i hi => by simp [hi]
  smul_mem' := by
    intro c x hx
    exact hx.mono fun i hi => by simp [hi]

def GermRing : Type :=
  (∀ i, X i) ⧸ germIdeal u X
deriving CommRing

namespace GermRing

variable {X}

def mk : (∀ i, X i) →+* GermRing u X := Ideal.Quotient.mk _

lemma surj : Function.Surjective (mk u (X := X)) :=
  Ideal.Quotient.mk_surjective

variable {u}

lemma eq_zero {x : ∀ i, X i} :
    mk u x = 0 ↔ ∀ᶠ i in u, x i = 0 :=
  Ideal.Quotient.eq_zero_iff_mem

lemma eq {x y : ∀ i, X i} :
    mk u x = mk u y ↔ ∀ᶠ i in u, x i = y i := by
  rw [← sub_eq_zero, ← map_sub, eq_zero]
  simp [sub_eq_zero]

lemma cast_zero {n : ℕ} (h : ∀ i, (n : X i) = 0) :
    (n : GermRing u X) = 0 := by
  rw [← map_natCast (mk u), eq_zero]
  simpa only [Pi.natCast_apply] using Eventually.of_forall h

variable {Y : ι → Type} [∀ i, CommRing (Y i)]

def map (f : ∀ i, X i →+* Y i) : GermRing u X →+* GermRing u Y :=
  Ideal.Quotient.lift _ ((mk u).comp (RingHom.pi fun i => (f i).comp (Pi.evalRingHom X i)))
    (fun _ hx => eq_zero.mpr (hx.mono fun i hi => (congrArg (f i) hi).trans (map_zero _)))

@[simp] lemma map_mk (f : ∀ i, X i →+* Y i) (x : ∀ i, X i) :
    map f (mk u x) = mk u (fun i => f i (x i)) := by
  rfl

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

-- Lift the full Witt vector before taking the germ. Only finitely many
-- coordinates are needed to show that the truncated result is independent of the lift.
def witt : WittVector p (GermRing u X) →+* GermRing u (fun i => W p n (X i)) :=
  RingHom.liftOfSurjective (WittVector.map (mk u))
    (WittVector.map_surjective _ (surj u))
    ⟨(mk u).comp (RingHom.pi fun i => (W.map (Pi.evalRingHom X i)).comp W.ofFull), by
      intro x hx
      rw [RingHom.mem_ker] at hx ⊢
      have h : ∀ᶠ i in u, ∀ j : Fin n, x.coeff j i = 0 := by
        refine eventually_all.mpr fun j => eq_zero.mp ?_
        rw [← WittVector.map_coeff, hx, WittVector.zero_coeff]
      exact eq_zero.mpr (h.mono fun i hi => W.ext fun j => (hi j).trans (W.slot_zero _).symm)⟩

lemma witt_teich (x : ∀ i, X i) :
    witt (n := n) (WittVector.teichmuller p (mk u x)) =
      mk u (fun i => W.teich (x i)) := by
  rw [← WittVector.map_teichmuller, witt, RingHom.liftOfSurjective_comp_apply]
  exact congrArg (mk u) (funext fun i => W.map_teich (Pi.evalRingHom X i) x)

end GermRing
end OAI.NumberTheory.Beal.Jets
