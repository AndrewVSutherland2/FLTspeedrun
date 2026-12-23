-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.Jets.Main
noncomputable section
namespace OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith Cone ProbeCalculus Filter NumberField Build
namespace Build
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
variable {v : FinPlace K} {κ : ℝ}
local notation "p" => v.resPrime.val
def reindex (v : FinPlace K)  :=
  Equiv.ofBijective _ mk F emb_inj v emb_surj v

variable («Z» : ScaledModel v κ) [Z.WindowLaws] (hκ b)
def ghost (s : Slot v.resPrime K) I (g : Strip b)  :=
  if hs : s.1 ≤ b.shifts then
    (high «Z» hκ b hs |>.heights I g).pull
      (listen «Z» b s.1 F V reindex v symm s.2 · |>.toAddMonoidHom)
  else ⊥

variable {«Z» hκ b}
variable {s : Slot v.resPrime K}
local notation "L" => ghost «Z» hκ b
lemma ghost_tracks (hs : s.1 ≤ b.shifts) I : Tracks <| L s I := by
  unfold ghost
  simpa only [dite_eq_left hs] using high «Z» hκ b hs |>.tracks I |>.pull _

variable {«P» : Prism v.resPrime K} {«C» : Coeff Z.U P.R G «X» «Z» b}
variable (hκ)
def assemble (hC : Placed «Z» b «C») : Frame Z.series «P» b where
  «X» := «X» «Z» b
  literal := lit «Z» b
  «C» := «C»
  compatible := hC.compatibility
  «F» := mainProbe «Z» hκ b
  cap_F _ _ := cap_main
  ceil_F _ _ := tracks_main.ceil
  sup_F _ := tracks_main.sup
  cool_F _ := tracks_main.cool
  interp_F _ := tracks_main.curved
  saturate _ _ _ _ hD hg := saturate_main hD hg
  stable _ _ := stable_main
  teich := teich_main hC
  gate a := gate_main a
  ghost := L
  ghost_le {s} hs I g := by
    refine BProbe.le_iff.mpr names «W» x hx J
    obtain ⟨ht,hb⟩ := has_main.mp hx
    rw [ghost, dite_eq_left hs, BProbe.has_pull]
    let τ := reindex v |>.symm s.2
    refine ⟨ht,World.has_sum (d:= Finset.univ) (μ i _ high «Z» hκ b hs |>.has_mul
        (branch «Z» b τ · G Over.basis K i)
        (has_late «Z» hκ b hs g F hb i)) |>.congr
      (Eventually.of_forall ν j funext ν ω J)⟩
    change _ = listen «Z» b _ _ _ _
    rw [Finset.sum_apply, Finset.sum_apply, listen_sum]
    exact Finset.sum_congr rfl μ _ _ mul_comm ..
  ghost_killed {s} hs I g := by
    rw [ghost, dite_eq_left hs, BProbe.pull_pull]
    let τ := reindex v |>.symm s.2
    have he : emb v τ = s.2 := reindex v |>.apply_symm_apply _
    have h := hC.eta s.1 τ
    rw [he, Prod.mk.eta] at h
    refine BProbe.pull_congr _ (h.mono names j hj x J) |>.trans F BProbe.pull_zero _
    change listen «Z» b s.1 τ j M G C.rep _ j x = 0
    rw [map_mul, hj, zero_mul]
  sup_ghost hs I := ghost_tracks hs I |>.sup
  interp_ghost hs I := ghost_tracks hs I |>.curved
  cap_ghost_le hs I g := by
    rw [ghost, dite_eq_left hs]
    apply BProbe.cap_pull_le .. |>.trans
    simp [Project.cap]
  le_cap_ghost hs I _ _ _ hD hg := by
    simpa [ghost, dite_eq_left hs] using le_cap_high «Z» hκ b hs I hD hg _

lemma realized (hC : Placed «Z» b «C») : Realized <| assemble hκ hC := by
  intro n hn τ g «W» c x ht ha
  let l j z := lit «Z» b j <| modO _ z
  let y := τ⁻¹ • x
  let z  := μ j ω Z.glob j <| y j ω
  change W.Has (L _ .. |>.raw.focus ..) (μ j ω l ..) ↔ _
  have ty : W.Typed c.I y := ht.map k (τ⁻¹ • ·)
  have ay  := ha.map k (τ⁻¹ • ·)
  have em : V reindex v symm Res emb = τ := reindex v |>.symm_apply_apply τ
  rw [ghost, dite_eq_left <| by omega, em, BProbe.raw_pull,
      ← Probe.pull_focus _ _ _ c.le, World.has_pull,
      and_iff_right <| World.has_tap.mpr mk F ht.map l ha.map l]
  have hp := high «Z» hκ b hn |>.has_focus c g z
  rw [and_iff_right <| World.has_tap.mpr mk F ty.map _ ay.map _] at hp
  rw [(by
    funext
    change listen _ _ _ _ _ (lit _ _ _ _) = _
    rw [lit_modO, listen_r]
    rfl : (μ j ω listen .. |>.toAddMonoidHom _) =
      μ j ω Red.mk _ |>.toAddMonoidHom <| z ..), ← hp]
  use .«mk» ty ay, ν h h.has
end Build

/-- The lower jet theorem. The hypotheses are two other components:
the profile laws, and the arithmetic prisms. -/
theorem lower [Profiles] K [Field K] [NumberField K] [IsGalois ℚ K] : Prisms K → Lower K := by
  intro h v
  obtain ⟨«P»,hP⟩ := h v.resPrime
  use «P»
  intro κ «Z» hκ b
  obtain ⟨_,hC⟩ := place «Z» b hP
  exact mk _ realized hκ hC
