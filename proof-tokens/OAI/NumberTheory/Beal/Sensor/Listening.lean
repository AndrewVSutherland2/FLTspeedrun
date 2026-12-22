-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.ProbeCalculus.Raise
import OAI.NumberTheory.Beal.Sensor.Multiplexing
import OAI.NumberTheory.Beal.Profile.Existence

/-!
# Listening lemmas

 Hear a profile on a scaled input by
listening through a different profile on the input (and conversely).
-/

noncomputable section

/-! Further rules for raising readings. -/

namespace OAI.NumberTheory.Beal.ProbeCalculus
open Cone Filter
variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
  {X Y : ι → Type} {I : Sector} {A : ∀ i, Env (X i)}

section
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]
theorem World.has_shift_neg {W : World L} {P : Probe L I Y} {a } {y : W.Val Y} :
    (W.shift <| -a).Has P y ↔ W.Has (P.shift a) y := by
  rw [← has_shift , shift_shift, neg_add_cancel, shift_zero]

variable [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
    {f : ∀ i, X i → Y i} {t : ℝ}

theorem Probe.raise_read (P : Probe L I Y) (hf : ∀ᶠ i in u, (A i).Typed I <| f i) (ht : 0 ≤ t) :
    (P.read f : Read L A).raise t = Read.raise ⊥ t ⊔ (P.shift <| up t).read f := by
  apply Read.ext
  simp_all [World.sees_raise, World.sees_read, World.has_shift_neg, World.sees_sup, World.sees_bot,
    and_iff_right]

theorem Probe.ub_raise_read (P Q : Probe L I Y) (hf : ∀ᶠ i in u, (A i).Typed I <| f i) (ht : 0 ≤ t)
  :
    ((P.read f : Read L A).raise t).UB ((Q.read f).raise t) <| P.defect Q := by
  rw [P.raise_read hf ht, Q.raise_read hf ht, ← defect_shift ..]
  exact (read_ub hf ..).sup_left _
end

variable [∀ i, Finite (X i)] [∀ i, Nonempty (X i)] {t : ℝ}
theorem Read.cost_tap_drift [Costs] (ht : 0 ≤ t) :
    (tap (up t) fun _ => id : Read L A).cost =
      Asymptotic.mk u fun i => (A i).drift <| up t := by
  rw [← zero_add <| Asymptotic.mk _ _, ← cost_bot  (A := A), ← (by
    refine le_bot_iff.mp <| le_iff.mpr fun W x hx => ?_
    exact W.sees_tap.mpr ⟨hx.assigns, hx.assigns.zero.cool <| by simp_all⟩ : (tap (-up t) fun _ =>
      id : Read L A) = ⊥),
    (realizes_tap ..).cost, (realizes_tap ..).cost, ← Asymptotic.mk_add]
  simp [← Costs.cost_shift _ <| (Body.sep_tap _).add_right _, add_comm]
end OAI.NumberTheory.Beal.ProbeCalculus

namespace OAI.NumberTheory.Beal.Sensor
open Cone OAI.NumberTheory.Transcendence.Arith ProbeCalculus Profile
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
  {L : ScaledModel v κ} {W : World L.series} {c : Cut} {I : Sector} {f : ℝ → ℝ} {a : ℝ}
  {x : W.Val L.R}

section Sectors
theorem has_piece_iff (hx : W.Typed c.J x) :
    W.Has (L.view c .id a f) x ↔ W.Has (L.win c.J .id a f) x := by
  rw [← L.view_res , World.has_res c.le, and_iff_right hx]

theorem has_auto_apart (hx : W.Typed I x) (hy : W.At (up a) x) (hi : I ≤ c.I) (ha : c.J.Apart I) :
    W.Has (L.view c .id a f) x := by
  refine ((World.has_res hi).mp ?_).2
  rw [ScaledModel.view, Probe.res_focus_apart _ _ c.le hi ha]
  apply World.has_tap.mpr <;> simp_all

theorem has_full_iff [L.WindowLaws] {p : Finset Sector} (hp : I.Partition p)
    (hne : Nonempty ↥p) (hf : Radial a f) :
    W.Has (L.win I .id a f) x ↔
    ∀ J : p, W.Has (L.view ⟨I,J,hp.le J.property⟩ .id a f) x := by
  refine ⟨fun h J => h.mono (L.view_le_win hf), fun h => ?_⟩
  let P (J : p) : Probe L.series I L.R := L.view ⟨I,J,hp.le J.property⟩ .id a f
  have hu : W.Has (Finset.univ.sup' Finset.univ_nonempty P) x := World.has_sup'.mpr (fun J _ => h J)
  refine hu.mono ((Probe.le_partition hp).mpr fun J hJ => ?_)
  refine le_trans ?_ (Probe.res_mono (hp.le hJ) (Finset.le_sup' P (Finset.mem_univ (⟨J,hJ⟩ : p))))
  rw [L.win_res hf (hp.le hJ)]
  exact (L.view_res (c := ⟨I,J,hp.le hJ⟩)).ge
end Sectors

section Listen
variable [L.WindowLaws] {u : ∀ k, L.R k} {d : ℝ}
/-- Assuming the floor, listening on the input is equivalent to hearing
on the output. -/
theorem has_mul_iff (hf : Radial 0 f)
    (ha : 0 ≤ a) (hu : L.Val u d) (hx : W.Typed c.I x) (ht : W.At (up a) x) :
    W.Has (L.view c .id 0 f) (fun k w => u k * x k w) ↔
      (W.shift <| -up a).Has (L.view c .id 0 <| listen a d f) x := by
  have hz : W.At (up 0) x
  apply ht.cool
  simp_all
  rw [World.has_shift_neg, L.view_shift <| radial_listen ha hu.nonneg hf, zero_add, (by
    grind [listen, max_add_add_right, zero_add, max_assoc, max_eq_left] : (fun r => listen .. + a) =
      fun r => max a <| max 0 <| f r - d / r),
    ← L.view_raise (hf.tilt hu.nonneg) ha, ← L.view_pull_scale hf hu,
    World.has_sup, World.has_pull, World.has_tap, World.has_tap,
    and_iff_left <| by simp_all, and_iff_right <| by simp_all]
  rfl

/-- Automatic listening when no positive depths are requested. -/
theorem has_mul_auto (hf : Radial 0 f)
    (ha : 0 ≤ a) (hu : L.Val u d) (hx : W.Typed c.I x) (ht : W.At (up a) x)
    (h : ∀ r, 0 < r → listen a d f r = 0) : W.Has (L.view c .id 0 f) fun k w => u k * x k w := by
  rw [has_mul_iff hf ha hu hx ht,
    L.view_congr (radial_listen ha hu.nonneg hf) (.const _) h,
    L.view_const, World.has_tap, World.shift_typed, World.shift_at,
    sub_neg_eq_add, up_zero, zero_add]
  grind
end Listen
end OAI.NumberTheory.Beal.Sensor
