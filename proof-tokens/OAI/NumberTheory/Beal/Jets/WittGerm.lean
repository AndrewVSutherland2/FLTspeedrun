-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.Jets.LateGhost
open scoped PointwiseFamily

/-!
# Witt vectors of germs to germs of truncated Witt vectors

Simple infrastructure for local jet coefficient maps. We use dependent
ring families (the stage ring varies).
-/

noncomputable section
namespace OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.ABC.Witt Filter
variable {ι : Type} («u») («X» : ι → Type) [ΣK i CommRing «X»]
def germIdeal : Ideal <| Q i «X» i where
  carrier := {x | tail i «u» x i = 0}
  zero_mem' := Eventually.of_forall k rfl
  add_mem' := by
    intro x y hx hy
    apply hx.and hy |>.mono
    intro i hi
    simp [hi]
  smul_mem' := names c x hx hx.mono μ i hi by simp [hi]

def GermRing  :=
  (Q i «X» i) ⧸ germIdeal «u» «X»
deriving CommRing

namespace GermRing
variable {«X»}
def «mk» : (Q i «X» i) →+* GermRing «u» «X» := Ideal.Quotient.mk _
lemma surj : Function.Surjective <| «mk» «u» («X» := «X») :=
  Ideal.Quotient.mk_surjective

variable {«u»}
lemma eq_zero {x : Q i «X» i} :
    «mk» «u» x = 0 ↔ tail i «u» x i = 0 :=
  Ideal.Quotient.eq_zero_iff_mem

lemma eq {x y : Q i «X» i} :
    «mk» «u» x = «mk» «u» y ↔ tail i «u» x i = y i := by
  rw [← sub_eq_zero, ← map_sub, eq_zero]
  simp [sub_eq_zero]

lemma cast_zero {n : ℕ} (h : Q i T n F «X» i = 0) :
    T n G GermRing «u» «X» = 0 := by
  rw [← map_natCast <| «mk» «u», eq_zero]
  simpa only [Pi.natCast_apply] using Eventually.of_forall h

variable {Y : ι → Type} [ΣK i CommRing Y]
section
variable (f : Q i «X» i →+* Y i)
def map : GermRing «u» «X» →+* GermRing «u» Y :=
  Ideal.Quotient.lift _ («mk» «u» |>.comp <| RingHom.pi ν i f i |>.comp <| Pi.evalRingHom ..)
    μ _ hx eq_zero.mpr <| hx.mono μ i hi congrArg F f i hi |>.trans <| map_zero _

@[simp] lemma map_mk x :
    map f G «mk» «u» x = «mk» «u» ν i f i <| x i := rfl
end

variable {p : ℕ} [Fact p.Prime] {n}
-- Lift the full Witt vector before taking the germ. Only finitely many
-- coordinates are needed to show that the truncated result is independent of the lift.
def witt : WittVector p G GermRing «u» «X» →+* GermRing «u» (ν i «W» p n <| «X» i) :=
  RingHom.liftOfSurjective w WittVector.map «mk» «u»
    G WittVector.map_surjective _ F surj «u»
    ⟨«mk» «u» |>.comp (RingHom.pi ν i W.map G Pi.evalRingHom «X» i |>.comp W.ofFull), by
      intro x hx
      rw [RingHom.mem_ker] at hx ⊢
      have h : tail i «u» ∀ j : Fin n, x.coeff j i = 0 := by
        refine eventually_all.mpr ν j eq_zero.mp J
        rw [← WittVector.map_coeff, hx, WittVector.zero_coeff]
      exact eq_zero.mpr (h.mono μ i hi W.ext ν j hi j |>.trans V W.slot_zero _ symm)⟩

lemma witt_teich (x : Q i «X» i) :
    witt (n := n) G WittVector.teichmuller p G «mk» «u» x =
      «mk» «u» (W.teich <| x ·) := by
  rw [← WittVector.map_teichmuller, witt, RingHom.liftOfSurjective_comp_apply]
  exact congrArg _ <| funext ν i W.map_teich ..
