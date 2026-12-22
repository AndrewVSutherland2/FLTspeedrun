-- Revised for ShortFLT9, adapted from OpenAI.
/-
Compare Mathlib.FieldTheory.Finite.Trace.
The Fact instance.

Copyright (c) 2022 Michael Stoll. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Stoll
-/
import OAI.NumberTheory.Beal.WindowPrice.Recession
import OAI.NumberTheory.Beal.Segre.Thermal
import OAI.NumberTheory.Transcendence.Arith.Place.Below
noncomputable section
set_option autoImplicit false
namespace OAI.NumberTheory.Beal.Segre
open NumberField OAI.NumberTheory.Transcendence.Arith Cone ProbeCalculus Degree WindowPrice Filter
open Real
variable (K : Type) [Field K] [NumberField K]
section
variable (F : Type) [Field F] [Finite F]
lemma encode p [Fact p.Prime] [CharP F p] :
    ∃ (n : ℕ) (e : F →+ Fin n → ModO K p), Function.Injective e := by
  have : Nontrivial <| ModO K p
  rw [← Finite.one_lt_card_iff_nontrivial, ModO.card]
  exact one_lt_pow₀ (Fact.out (p := p.Prime)).one_lt Module.finrank_pos.ne'
  let i : ZMod p →+* ModO K p := ZMod.castHom (ringChar.dvd <| ModO.cast_self _) _
  let := (ZMod.castHom (dvd_refl p) F).toAlgebra
  let b := Module.finBasis (ZMod p) F
  exact ⟨_, AddMonoidHom.pi fun j => i.toAddMonoidHom.comp (b.coord j).toAddMonoidHom,
    fun _ _ h => b.equivFun.injective <| funext fun j => i.injective <| congrFun h j⟩

lemma mask_test p [Fact p.Prime] [CharP F p]
    {X } [Finite X] [Nonempty X] {A }
    (c : Cut) (f : X → F) (hf : A.Typed c.I f) t :
    ∃ τ : Test K A, τ.Taps ∧
      ∀ v κ (Z : ScaledModel v κ), τ.read Z =
        (Probe.mask (I := c.I) c.J 0 <| up t).read fun _ => f := by
  obtain ⟨n,e,he⟩ := encode K F p
  choose lift hl using modO_surjective (K := K) 
  let g i a := lift <| e a i
  let τ i : Tap .. := ⟨c, g i ∘ f, hf.post _, p⟩
  use ∑ i, Test.tap (τ i) t
  constructor
  simp
  intro v κ Z
  rw [Test.read_sum]
  have hread i : (Test.tap (τ i) t).read Z =
      (Probe.mask (I := c.I) c.J 0 <| up t).read fun _ x => e (f x) i
  rw [Test.read_tap, Tap.read, Read.tapMod_ne_zero]
  grind
  simp_rw [hread]
  apply Read.ext
  intro W x hx
  have hg i : ∀ᶠ _ : Z.ι in Z.U, A.Typed c.I fun y => e _ i :=
    .of_forall fun _ => hf.post fun z => e z i
  rw [World.sees_finset_sup, World.sees_read <| .of_forall fun _ => hf]
  simp only [World.sees_read <| hg _, hx, true_and, Finset.mem_univ, forall_true_left]
  apply (World.has_mask_pi c.le _).symm.trans
  use World.has_mask_of_injective c.le _ <| .of_forall fun _ => he, fun h => h.mask_map c.le _

lemma standard {ι } {u : Ultrafilter ι} L g n t :
    Asymptotic.const u (Asymptotic.st (taps L g n F t).cost) = (taps L g n F t).cost := by
  let P : Probe L g.all fun _ => F := Probe.mask g.mid 0 <| up t
  have hc := (Read.ub_finset_sup 
      fun k _ => Probe.read_ub_bot (typed_output k) P : (taps ..).UB
      _ <| ∑ _ : Fin <| 2*n-1, P.defect _).cost
  unfold P Probe.mask at hc
  rw [Finset.sup_bot, Read.cost_bot, zero_add,
    ← Probe.focus_tap 0 g.mid_le, Probe.defect_focus _ _ _ g.mid_le,
    Probe.defect_tap, Asymptotic.mk_const, ← map_sum] at hc
  exact Asymptotic.const_st_of_nonneg (Read.cost_nonneg _) hc

lemma test p [Fact p.Prime] [CharP F p] g n t :
    ∃ τ : Test K <| env g n F, τ.Taps ∧
      ∀ {v } {κ } (Z : ScaledModel v κ),
        Asymptotic.const Z.U (Z.testPrice.cost τ) = (taps Z.series g n F t).cost := by
  choose τ ht hr using fun k : Fin _ =>
    mask_test K F p ⟨_,_,g.mid_le⟩ (fun x => coeff x k)
      (typed  _) t
  use ∑ k, τ k, (Test.all_sum ..).mpr <| by grind
  intro v κ Z
  unfold ScaledModel.testPrice
  simp
  simp_rw [hr]
  exact standard ..
end

variable {K}
/-- Finite-field Segre saturation for any lab whose bill agrees with
the system's cold bill on pure tap tests. -/
theorem saturated [Profiles] [Bose] [SegreTheory] (P : WindowPrice.System K)
    {v } {κ } (Z : ScaledModel v κ)
    (h : Z.testPrice.SameTaps P.C) : Saturated Z.series := by
  intro g n F _ _ t ht
  have : Fact _ := ⟨CharP.char_is_prime F _⟩
  obtain ⟨w,hw⟩ := pPlaces_nonempty K <| ringChar F
  obtain ⟨τ,hτ,hr⟩ := test K F ..
  have : CharP F w.resPrime.val := (mem_pPlaces.mp hw).symm ▸ inferInstanceAs (CharP ..)
  rw [← hr Z, Asymptotic.const_le, h hτ, ← P.taps w one_pos hτ]
  apply (P.W_transfer w one_pos).le (.const _) <| .cost τ
  intro L
  rw [← Asymptotic.const_le , hr]
  exact thermal L g n F one_pos ht
end OAI.NumberTheory.Beal.Segre
