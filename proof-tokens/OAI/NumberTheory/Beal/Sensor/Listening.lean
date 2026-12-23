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
variable {ι «u»} {L : Series «u»}
  {«X» Y : ι → Type} {I} {A : Q i Env F «X» i}

section
variable [Q i Finite F Y i] [Q i AddCommGroup F Y i]
theorem World.has_shift_neg {«W» : World L} {«P» : Probe L I Y} {a } {y : W.Val Y} :
    (W.shift <| -a).Has «P» y ↔ W.Has F P.shift a y := by
  rw [← has_shift , shift_shift, neg_add_cancel, shift_zero]

variable [Q i Finite F «X» i] [Q i Nonempty F «X» i]
    {f : Q i «X» i → Y i} {t}

theorem Probe.raise_read («P» : Probe L I Y) : (tail i «u» V A i Typed I <| f i) → Z t →
    (P.read f : Read L A).raise t = Read.raise ⊥ t ⊔ V P.shift F up t read f :=
  by
  intro hf ht
  apply Read.ext
  simp_all [World.sees_raise, World.sees_read, World.has_shift_neg, World.sees_sup, World.sees_bot,
    and_iff_right]

theorem Probe.ub_raise_read («P» «Q»: Probe L I Y) (hf : tail i «u» V A i Typed I <| f i) (ht : Z t)
  :
    (P.read f : Read L A).raise t |>.UB (Q.read f |>.raise t) <| P.defect «Q» := by
  rw [P.raise_read hf ht, Q.raise_read hf ht, ← defect_shift ..]
  exact read_ub hf .. |>.sup_left _
end

variable [Q i Finite F «X» i] [Q i Nonempty F «X» i] {t}
theorem Read.cost_tap_drift [Costs] : Z t → (tap F up t k id : Read L A).cost =
      Asymptotic.mk «u» ν i A i |>.drift <| up t := by
  intro ht
  rw [← zero_add <| Asymptotic.mk _ _, ← cost_bot  (A := A), ← (by
    refine le_bot_iff.mp <| le_iff.mpr names «W» x hx J
    exact W.sees_tap.mpr ⟨hx.assigns,hx.assigns.zero.cool <| by simp_all⟩: (tap
        (-up t) k id: Read L A) = ⊥),
    realizes_tap .. |>.cost, realizes_tap .. |>.cost, ← Asymptotic.mk_add]
  simp [← Costs.cost_shift _ <| Body.sep_tap _ |>.add_right _, add_comm]
end OAI.NumberTheory.Beal.ProbeCalculus

namespace OAI.NumberTheory.Beal.Sensor
open Cone OAI.NumberTheory.Transcendence.Arith ProbeCalculus Profile
variable {K} [Field K] [NumberField K] {v : FinPlace K} {κ}
  {L : ScaledModel v κ} {«W» : World L.series} {c I f a}
  {x}

section Sectors
theorem has_piece_iff (hx : W.Typed c.J x) :
    W.Has (L.view c .id a f) x ↔ W.Has (L.win c.J .id a f) x := by
  rw [← L.view_res , World.has_res c.le, and_iff_right hx]

theorem has_auto_apart : W.Typed I x → W.At F up a x → I ≤ c.I → c.J.Apart I → W.Has
    (L.view c .id a f) x :=
  by
  intro hx hy hi ha
  refine World.has_res hi |>.mp J |>.2
  rw [ScaledModel.view, Probe.res_focus_apart _ _ c.le hi ha]
  apply World.has_tap.mpr <;> simp_all

theorem has_full_iff [L.WindowLaws] {p : Finset Sector} (hp : I.Partition p)
    (hne : Nonempty ↥p) (hf : Radial a f) :
    W.Has (L.win I .id a f) x ↔
    ∀ «J» : p, W.Has (L.view ⟨I,«J»,hp.le J.property⟩ .id a f) x := by
  refine ⟨μ h «J» h.mono <| L.view_le_win hf, ν h J⟩
  let «P» («J» : p) : Probe L.series I L.R := L.view ⟨I,«J»,hp.le J.property⟩ .id a f
  have hu : W.Has G Finset.univ.sup' Finset.univ_nonempty «P» x := World.has_sup'.mpr μ «J» _ h «J»
  refine hu.mono <| Probe.le_partition hp |>.mpr μ «J» hJ J
  refine le_trans J <| Probe.res_mono F hp.le hJ <| Finset.le_sup' «P»
      <| Finset.mem_univ T ⟨«J»,hJ⟩ p
  rw [L.win_res hf <| hp.le hJ]
  exact L.view_res (c := receipt I «J» hp.le hJ) |>.ge
end Sectors

section Listen
variable [L.WindowLaws] {«u» d}
/-- Assuming the floor, listening on the input is equivalent to hearing
on the output. -/
theorem has_mul_iff (hf : Radial 0 f)
    (ha : Z a) (hu : L.Val «u» d) (hx : W.Typed c.I x) (ht : W.At F up a x) :
    W.Has (L.view c .id 0 f) (μ «k» «w» «u» «k» * x «k» «w») ↔
      (W.shift <| -up a).Has (L.view c .id 0 <| listen a d f) x := by
  have hz : W.At F up 0 x
  apply ht.cool
  simp_all
  rw [World.has_shift_neg, L.view_shift <| radial_listen ha hu.nonneg hf, zero_add, (by
    grind [listen, max_add_add_right, zero_add, max_assoc, max_eq_left] : (ν r listen .. + a) =
      ν r max a <| max 0 <| f r - d / r),
    ← L.view_raise F hf.tilt hu.nonneg ha, ← L.view_pull_scale hf hu,
    World.has_sup, World.has_pull, World.has_tap, World.has_tap,
    and_iff_left <| by simp_all, and_iff_right <| by simp_all]
  rfl

/-- Automatic listening when no positive depths are requested. -/
theorem has_mul_auto: Radial 0 f → Z a → L.Val «u» d → W.Typed c.I x → W.At F up a x →
    (Q r OVal r → listen a d f r = 0) → W.Has (L.view c .id 0 f) μ «k» «w» «u» «k» * x «k» «w» :=
  by
  intro hf ha hu hx ht h
  rw [has_mul_iff hf ha hu hx ht,
    L.view_congr W radial_listen ha hu.nonneg hf F .const _ h,
    L.view_const, World.has_tap, World.shift_typed, World.shift_at,
    sub_neg_eq_add, up_zero, zero_add]
  grind
