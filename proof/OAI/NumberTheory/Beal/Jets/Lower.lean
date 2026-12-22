module -- Revised for ShortFLT9, adapted from OpenAI.

public import OAI.NumberTheory.Beal.JetBounds.Cover
public import OAI.NumberTheory.Beal.Jets.PrismLift

import OAI.NumberTheory.Beal.Jets.Main
import OAI.NumberTheory.Beal.ProbeCalculus.SaturationSupplies

noncomputable section
namespace OAI.NumberTheory.Beal.Jets

open OAI.NumberTheory.Transcendence.Arith Cone ProbeCalculus Filter NumberField Build

namespace Build

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
variable {v : FinPlace K} {κ : ℝ}

local notation "p" => v.resPrime.val

variable (Z : ScaledModel v κ) (b : Budget v.resPrime)

private def ghost (s : Slot v.resPrime K) (I : Sector) (g : Strip b) : BProbe Z.series I (X Z b) :=
  if s.1 ≤ b.shifts then
    (highs Z b s.1 I g).pull
      (fun j => (listen Z b s.1 (Function.invFun (emb v) s.2) j).toAddMonoidHom)
  else ⊥

variable {Z b} [Z.WindowLaws] (hκ : 0 < κ)
variable {s : Slot v.resPrime K}

local notation "G" => ghost Z b

include hκ in
private lemma ghost_tracks (hs : s.1 ≤ b.shifts) (I : Sector) : Tracks (b := b) (G s I) := by
  unfold ghost
  simp only [ite_eq_left hs]
  exact ((high Z hκ b hs).tracks I).pull _

variable {P : Prism v.resPrime K} {C : Coeff Z.U P.R (X Z b)}

include hκ in
private lemma assemble (hC : Placed Z b C) : ∃ T : Frame Z.series P b, Realized T := by
  refine ⟨{
  X := X Z b
  literal := lit Z b
  C := C
  compatible := hC.compatibility
  «F» := mainProbe Z b
  cap_F _ _ := cap_main hκ
  ceil_F _ _ := (tracks_main hκ).ceil
  sup_F _ := (tracks_main hκ).sup
  cool_F _ := (tracks_main hκ).cool
  interp_F _ := (tracks_main hκ).curved
  saturate _ _ _ _ hD hg := saturate_main hκ hD hg
  stable _ _ := stable_main hκ
  teich := teich_main hκ hC
  gate a := gate_main hκ a
  ghost := G
  ghost_le {s} hs I g := by
    refine BProbe.le_iff.mpr fun W x hx => ?_
    obtain ⟨ht,hb⟩ := has_main.mp hx
    rw [ghost, ite_eq_left hs, BProbe.has_pull]
    let τ := Function.invFun (emb v) s.2
    refine ⟨ht, (World.has_sum (d := Finset.univ) (fun i _ =>
      (high Z hκ b hs).has_mul (fun j => branch Z b τ j (Over.basis K i))
        (has_late Z hκ b hs g (hb i)))).congr
      (Eventually.of_forall fun j => funext fun ω => ?_)⟩
    change _ = listen Z b _ _ _ _
    rw [Finset.sum_apply, Finset.sum_apply, listen_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_comm ..
  ghost_killed {s} hs I g := by
    rw [ghost, ite_eq_left hs, BProbe.pull_pull]
    let τ := Function.invFun (emb v) s.2
    have he : emb v τ = s.2 := Function.invFun_eq (emb_surj v _)
    have h := hC.eta s.1 τ
    rw [he, Prod.mk.eta] at h
    refine (BProbe.pull_congr _ (h.mono fun j hj x => ?_)).trans (BProbe.pull_zero _)
    change listen Z b s.1 τ j (C.rep _ j * x) = 0
    rw [map_mul, hj, zero_mul]
  sup_ghost hs I := (ghost_tracks hκ hs I).sup
  interp_ghost hs I := (ghost_tracks hκ hs I).curved
  cap_ghost_le hs I g := by
    rw [ghost, ite_eq_left hs]
    apply (BProbe.cap_pull_le ..).trans
    simp [(high Z hκ b hs).cap]
  le_cap_ghost hs I _ _ _ hD hg := by
    simpa [ghost, ite_eq_left hs] using le_cap_high Z hκ b hs I hD hg _ }, ?_⟩
  intro n hn τ g W c x ht ha
  let l (j : Z.ι) (z : 𝓞 K) := lit Z b j (modO _ z)
  let y := τ⁻¹ • x
  let z : W.Val Z.R := fun j ω => Z.glob j (y j ω)
  change W.Has ((G (n, emb v τ) c.J g).raw.focus c.I 0) (fun j ω => l j (x j ω)) ↔ _
  have ty : W.Typed c.I y := ht.map (fun _ => (τ⁻¹ • ·))
  have ay : W.At 0 y := ha.map (fun _ => (τ⁻¹ • ·))
  have em : Function.invFun (emb v) (emb v τ) = τ := Function.leftInverse_invFun (emb_inj v) τ
  rw [ghost, ite_eq_left (show (n, emb v τ).1 ≤ b.shifts from hn), em, BProbe.raw_pull,
      ← Probe.pull_focus _ _ _ c.le, World.has_pull,
      and_iff_right (World.has_tap.mpr ⟨ht.map l, ha.map l⟩)]
  have e : (fun j ω => (listen Z b n τ j).toAddMonoidHom (l j (x j ω))) =
      fun j ω => (Red.mk _).toAddMonoidHom (z j ω) := by
    funext j ω
    change listen _ _ _ _ _ (lit _ _ _ (modO _ _)) = _
    rw [lit_modO, listen_r, branch_def]
    rfl
  have hp := (high Z hκ b hn).has_focus c g z
  rw [and_iff_right (World.has_tap.mpr ⟨ty.map _,ay.map _⟩)] at hp
  rw [e, ← hp]
  exact ⟨fun h => ⟨ty,ay,h⟩, fun h => h.has⟩

end Build

/-- The lower jet theorem. The hypotheses are two other components:
the profile laws, and the arithmetic prisms. -/
public theorem lower [Profiles] (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    (h : Prisms K) : Lower K := by
  intro v
  obtain ⟨P,hP⟩ := h v.resPrime
  refine ⟨P, ?_⟩
  intro κ Z hκ b
  exact (place Z b hP).elim fun _ => assemble hκ

end OAI.NumberTheory.Beal.Jets
